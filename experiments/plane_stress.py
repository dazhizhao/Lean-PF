"""2D plane stress tests for Wu & Nguyen (2018), (2.14), (2.17)-(2.21), (2.37)-(2.40).

From Lean-PF: uv run --no-project --isolated --python .venv/bin/python \
    --with-requirements experiments/plane_stress_requirements.txt python -m experiments.plane_stress

Bilinear displacement components and damage on tensor quadrilaterals. Scikit-fem
provides the mesh, element maps, basis gradients, integration and Laplacian.
Units N, mm, MPa. Displacements are solved in mm divided by ft/E, stresses
in multiples of ft. No stiffness floor or history-field substitution.
"""
from pathlib import Path
import json
import os
import sys

for _key in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS",
             "OMP_NUM_THREADS", "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_key] = "1"

import numpy as np
import scipy
from scipy.sparse import bmat, csr_matrix, hstack
from scipy.sparse.linalg import spsolve
import skfem
from skfem import Basis, ElementQuad1, MeshQuad, asm
from skfem.models.poisson import laplace

E, FT, GF, L = 30000., 3., .008, 200.
EPS = FT/E
WC = 2*GF/FT


def maxnorm(x):
    return float(np.max(np.abs(x), initial=0.))


def operators(basis):
    """Sparse maps from scalar nodal values to values and derivatives at Gauss points."""
    m, q = basis.dx.shape
    k = len(basis.basis)
    cols = np.repeat(basis.element_dofs.T, q, axis=0).ravel()
    rows = np.repeat(np.arange(m*q), k)
    def form(a):
        data = np.stack(a, axis=-1).ravel()
        return csr_matrix((data, (rows, cols)), shape=(m*q, basis.N))
    fields = [phi[0] for phi in basis.basis]
    return (form(fields), form([p.grad[0] for p in fields]),
            form([p.grad[1] for p in fields]))


def constitutive(d, a):
    y = 1-d
    den = a+(1-a)*y**2
    return (y**2/den, -2*a*y/den**2, 2*a*(a-3*(1-a)*y**2)/den**3)


class Strip:
    """The origin is the intersection of the two midplanes. Symmetric half-height.

    'free': frictionless grips and free long sides. 'confined': long sides
    with uy=0, shear-free. 'clamp': full length, left edge fixed in x and y,
    right edge prescribed ux only. All short end faces are damage-free.
    """
    def __init__(self, b, nu, bc, n, H=10., model="H", gauss=3, full=False):
        if bc not in {"free","confined","clamp"} or model not in {"H","V","Veff"}:
            raise ValueError("unknown model or grip")
        if model != "H" and bc != "confined":
            raise ValueError("V comparison uses confined grips only")
        self.full = full
        self.b, self.nu, self.bc, self.n, self.H = b, nu, bc, n, H
        self.model, self.gauss = model, gauss
        self.a_ref = 2*E*GF/(np.pi*b*FT**2)
        self.a = self.a_ref
        self.kappa = 1-nu**2 if bc == "confined" else 1.
        self.peak = 1/np.sqrt(self.kappa) if model == "V" else 1.
        if model == "Veff":
            self.a /= self.kappa
        self.factor = 1 if bc == "clamp" else 2
        self.c = 1/(1-nu**2)
        self.mu = 1/(2*(1+nu))
        # h along the localization zone. Grow by at most 17% outside it.
        self.h = np.pi*b/(2*n)
        x = list(np.arange(n+1)*self.h)
        h = self.h
        while x[-1]+1.5*h < L/2:
            x.append(x[-1]+h)
            h = min(1.17*h, 4.)
        x = np.r_[x, L/2]
        if bc == "clamp":
            # Resolve the clamped corners with the same small edge size.
            tail = [0.]
            h = self.h
            while tail[-1] < H:
                tail.append(tail[-1]+h)
                h = min(1.17*h,4.)
            x = np.r_[-L/2+np.array(tail),-x[(x>0)&(x<L/2-tail[-1]-.5*h)][::-1],x]
        ny = max(3, int(np.ceil(H/(2*self.h))))
        y = np.linspace(0., H/2, ny+1)
        if full:
            if bc != "clamp":
                x = np.r_[-x[:0:-1], x]
            y = np.r_[-y[:0:-1], y]
        self.x, self.y = x, y
        mesh = MeshQuad.init_tensor(x, y)
        base = Basis(mesh, ElementQuad1(), intorder=2*gauss-2)
        self.N, self.X, self.Y = operators(base)
        self.dx = base.dx.reshape(-1)
        self.qx = base.global_coordinates()[0].reshape(-1)
        self.volumes = self.N.T @ self.dx
        self.lap = asm(laplace, base)
        self.nn = int(base.N)
        self.xx, self.yy = base.doflocs
        ix = self.xx
        iy = self.yy
        self.d0 = int(np.flatnonzero((ix == 0) & (iy == 0))[0])
        self.end = np.flatnonzero(ix == x[-1])
        self.left = np.flatnonzero(ix == x[0])
        # At a clamped upper-left corner omit the shared uy reaction.
        self.top = np.flatnonzero((iy == y[-1]) & ((bc != "clamp") | (ix != x[0])))
        self.mask = (ix != x[-1]) & ((ix != x[0]) | (bc != "clamp"))
        self.nod = np.lexsort((iy, ix)).reshape(len(x),len(y))
        self.rows = np.r_[np.flatnonzero((ix != x[0]) & (ix != x[-1])),
                          self.nn+np.flatnonzero((iy != 0) &
                             ((iy != y[-1]) | (bc != "confined")) &
                             ((ix != x[0]) | (bc != "clamp")))]
        self.quad_shape = base.dx.shape
        assert self.quad_shape[1]==gauss**2
        self.section_index = np.unique(np.round(self.qx,10),return_inverse=True)[1]
        self.col = np.searchsorted(x, self.qx)-1
        self.area = self.dx.sum()
        if full:
            self.mask = (ix != x[-1]) & (ix != x[0])
            self.rows = np.r_[np.flatnonzero(self.mask),
                              self.nn+np.flatnonzero(((abs(iy) != y[-1]) | (bc != "confined")) &
                                 ((ix != x[0]) | (bc != "clamp")))]
            return
        # Independent FE elastic reference with identical grips.
        z = np.zeros(3*self.nn)
        z[self.end] = 1.
        R, K, _ = self.residual(z, True)
        z[self.rows] = spsolve(K[self.rows][:,self.rows], -R[self.rows])
        self.intact = z
        self.ref = self.reaction(self.residual(z)[0])  # stress ratio per scaled displacement
        self.baseline = self.factor/self.ref
        F = self.fields(self.strain(z/self.ref))[3]
        self.nucleation = 1/np.sqrt((self.a/self.a_ref)*
                                np.max((self.N.T@(F*self.dx)/self.volumes)[self.mask]))
        self.diag = self.b**2*self.lap.diagonal()+self.volumes

    def strain(self, z):
        ux, uy, d = np.split(z, 3)
        return (self.X@ux, self.Y@uy, self.Y@ux+self.X@uy, self.N@d, self.X@d, self.Y@d)

    def fields(self, k):
        ex, ey, gamma, d, _, _ = k
        nu, c, mu = self.nu, self.c, self.mu
        sx = c*(ex+nu*ey)
        sy = c*(ey+nu*ex)
        tau = mu*gamma
        if self.model == "H":
            # Positive major principal effective stress squared, including shear.
            diff = sx-sy
            gap = np.hypot(diff, 2*tau)
            lam = np.maximum(0., (sx+sy+gap)/2)
            inv = np.divide(1., gap, out=np.zeros_like(gap), where=gap>0)
            px, py = .5*(1+diff*inv), .5*(1-diff*inv)
            F = lam**2
            grad = (2*lam*c*(px+nu*py), 2*lam*c*(py+nu*px), 4*lam*mu*tau*inv)
        else:
            F = sx*ex+sy*ey+tau*gamma
            grad = (2*sx, 2*sy, 2*tau)
        return sx, sy, tau, F, grad, constitutive(d, self.a)

    def residual(self, z, tangent=False, exact=None):
        # Damage row divided by 2Gf/(pi*b), mechanics by ft.
        k = self.strain(z) if exact is None else exact
        ex, ey, gamma, d, dx, dy = k
        sx, sy, tau, F, grad, (o, op, opp) = self.fields(k)
        w, N, X, Y = self.dx, self.N, self.X, self.Y
        W = w*o
        Fd = N.T@(w*(1-d+op*F/(2*self.a_ref)))
        if exact is None:
            Fd += self.b**2*(self.lap@z[2*self.nn:])
        else:
            Fd += self.b**2*(X.T@(w*dx)+Y.T@(w*dy))
        R = np.r_[X.T@(W*sx)+Y.T@(W*tau), Y.T@(W*sy)+X.T@(W*tau), Fd]
        K = None
        if tangent:
            def gram(A, weight, B):
                return A.T @ B.multiply(weight[:,None]).tocsr()
            xx, yy, xy = gram(X,W,X), gram(Y,W,Y), gram(X,W,Y)
            kxx = self.c*xx+self.mu*yy
            kyy = self.c*yy+self.mu*xx
            kxy = self.nu*self.c*xy+self.mu*xy.T
            T = w*op
            kxd = gram(X,T*sx,N)+gram(Y,T*tau,N)
            kyd = gram(Y,T*sy,N)+gram(X,T*tau,N)
            h = T/(2*self.a_ref)
            kdx = gram(N,h*grad[0],X)+gram(N,h*grad[2],Y)
            kdy = gram(N,h*grad[1],Y)+gram(N,h*grad[2],X)
            kdd = self.b**2*self.lap+gram(N,w*(-1+opp*F/(2*self.a_ref)),N)
            K = bmat([[kxx,kxy,kxd],[kxy.T,kyy,kyd],[kdx,kdy,kdd]],format="csr")
        return R,K,(k,o*sx,o*sy,o*tau)

    def reaction(self, R):
        return R[self.end].sum()/(self.H if self.full else self.H/2)

    def seed(self, damage):
        # Integrated analytical reference is used as initial guess only.
        x, y = self.xx, self.yy
        t = np.minimum(np.abs(x)/self.b, np.pi/2)
        z = 1-damage
        s = z*self.peak
        d = 1-np.hypot(np.sin(t), z*np.cos(t))
        extra = self.a*self.b*np.sign(x)*(np.arctan2(np.sin(t), z*np.cos(t))-z*t)
        if self.bc == "clamp":
            ans = self.intact*(s/self.ref)
            ans[:self.nn] += extra-extra.min()
            ux,uy,_ = np.split(ans,3)
        else:
            ux = self.kappa*(s*x+self.peak*extra)
            uy = -self.nu*s*y if self.bc == "free" else np.zeros_like(y)
        return np.r_[ux,uy,d]

    def exact(self, damage):
        # Restricted analytical lift, evaluated directly at Gauss points.
        t = np.minimum(np.abs(self.qx)/self.b, np.pi/2)
        z = 1-damage
        y = np.hypot(np.sin(t),z*np.cos(t))
        d = 1-y
        dx = -(1-z*z)*np.sin(t)*np.cos(t)/(y*self.b)
        s = z*self.peak
        ex = (1-self.nu**2)*s/constitutive(d,self.a)[0]
        return ex, d*0, d*0, d, dx, d*0

    def errors(self, z, R, lower):
        d = z[2*self.nn:]
        rd = R[2*self.nn:]
        # Natural residual of the damage obstacle. No centre multiplier.
        pg = np.minimum(d-lower, rd/self.volumes)
        return (maxnorm(R[self.rows]) / (self.H/2), maxnorm(pg[self.mask]))

    def solve(self, damage, init, lower, tol=2.e-9):
        """Primal-dual active set Newton continuation. Replace the prescribed
        central damage COLUMN by the right displacement column. The centre
        equilibrium ROW is retained. No prescribed damage along the band.
        """
        z = init.copy()
        n = self.nn
        d = z[2*n:]
        d[:] = np.maximum(lower,d)
        d[~self.mask] = 0
        d[self.d0] = damage
        for i in range(32):
            R,K,_ = self.residual(z,True)
            def merit(q,F):
                # Complementarity map with the same switching scale as the Newton rows.
                p = np.minimum((q[2*n:]-lower)*self.diag,F[2*n:])/self.volumes
                return max(maxnorm(F[self.rows])/(self.H/2),maxnorm(p[self.mask]))
            err = merit(z,R)
            if err<tol:
                return z,i
            active = self.mask & ((d-lower)*self.diag > R[2*n:])
            active[self.d0] = True
            ids = np.flatnonzero(active)
            rows = np.r_[self.rows, 2*n+ids]
            free = rows[rows != 2*n+self.d0]
            col = np.asarray(K[rows][:,self.end].sum(axis=1))
            A = hstack([K[rows][:,free], csr_matrix(col)],format="csc")
            step = np.zeros_like(z)
            step[2*n:][~active] = lower[~active]-d[~active]
            p = spsolve(A,-(R+K@step)[rows])
            step[free] = p[:-1]
            step[self.end] = p[-1]
            for back in range(14):
                trial = z + step*2.**(-back)
                if np.max(trial[2*n:]) >= 1:
                    continue
                new = merit(trial,self.residual(trial)[0])
                if new < err*(1-1.e-4*2.**(-back)):
                    break
            else:
                raise ArithmeticError(("line search",self.bc,self.b,self.nu,self.n,damage,i,err))
            z[:] = trial
        raise ArithmeticError(("convergence",self.bc,self.b,self.nu,self.n,damage,err))


    def reflection_test(self, z, lower):
        """Reassemble the reflected solution on the full bar. Do not
        constrain the former symmetry axes in either residual."""
        full = Strip(self.b,self.nu,self.bc,self.n,self.H,self.model,self.gauss,full=True)
        X,Y = full.xx,full.yy
        ids = self.nod[np.searchsorted(self.x, X if self.bc == "clamp" else abs(X)),
                       np.searchsorted(self.y, abs(Y))]
        ux,uy,d = np.split(z,3)
        ux = ux[ids] if self.bc == "clamp" else np.sign(X)*ux[ids]
        zz = np.r_[ux,np.sign(Y)*uy[ids],d[ids]]
        R = full.residual(zz)[0]
        return dict(full_nodes=full.nn,
                    full_Ru=maxnorm(R[full.rows])/self.H,
                    full_KKT=full.errors(zz,R,lower[ids])[1],
                    full_center=abs(R[2*full.nn+full.d0])/full.volumes[full.d0],
                    full_s=full.reaction(R))

    def tangent_test(self,z,step=2.e-6):
        """Finite difference of the full mixed residual, before condensation."""
        _,K,_ = self.residual(z,True)
        rng = np.random.default_rng(713)
        t = rng.standard_normal(len(z))
        # An independent random direction for the principal stress derivative.
        t[:2*self.nn] *= self.h
        t[2*self.nn:] *= .1
        deriv = K@t
        fd = (self.residual(z+step*t)[0]-self.residual(z-step*t)[0])/(2*step)
        return dict(step=step,relative_mech=maxnorm((fd-deriv)[:2*self.nn])/maxnorm(deriv[:2*self.nn]),
                    relative_phase=maxnorm((fd-deriv)[2*self.nn:])/maxnorm(deriv[2*self.nn:]))

    def measures(self, z, lower, exact=None):
        R,_,(k,xx,yy,xy) = self.residual(z,exact=exact)
        ex,ey,gamma,d,dx,dy = k
        D = z[2*self.nn:]
        rx,pg = self.errors(z,R,lower)
        rd = R[2*self.nn:]/self.volumes
        released = self.mask & (D>lower+1.e-9)
        history = self.mask & (lower>1.e-9) & ~released
        s = self.reaction(R)
        delta = self.factor*z[self.end[0]]*EPS
        opening = delta-self.baseline*s*EPS
        band = np.abs(self.qx) < np.pi*self.b/2
        # Width-averaged xx at each quadrature abscissa, and averages over x columns.
        # The latter are work-conjugate to Q1 displacement increments.
        def section(index):
            return np.bincount(index,weights=self.dx*xx)/np.bincount(index,weights=self.dx)
        mean = section(self.section_index)
        energy = .5*EPS*FT*(self.dx @ (ex*xx+ey*yy+gamma*xy))
        surface = GF/(np.pi*self.b)*(self.dx @ (d*(2-d)+self.b**2*(dx*dx+dy*dy)))
        scale = 2*self.factor/self.H/GF
        return dict(s=s,T_MPa=FT*s,delta_mm=delta,w_mm=opening,w_wc=opening/WC,
                    ref_error=s+opening/WC-1,
                    model_error=s/self.peak+opening/(WC*self.kappa*self.peak*
                        (1/self.kappa if self.model=="Veff" else 1))-1,
                    reaction_N=s*FT*self.H,
                    section_min_MPa=FT*mean.min(),section_max_MPa=FT*mean.max(),
                    column_balance=maxnorm(section(self.col)-s),
                    global_balance=abs(R[self.left].sum()+R[self.end].sum())/(self.H/2),
                    top_traction_MPa=FT*R[self.nn+self.top].sum()/(L/self.factor),
                    Ru=rx,KKT=pg,center_Rd=abs(rd[self.d0]),active_Rd=maxnorm(rd[released]),
                    neg_Rd=maxnorm(np.minimum(rd[self.mask],0.)),
                    complementarity=maxnorm((rd*(D-lower))[self.mask]),
                    history_pinned=int(history.sum()),healing=max(0.,float(np.max(lower-D))),
                    max_d=D.max(),transverse_d=np.ptp(D[self.nod],axis=1).max(),
                    grip_d=maxnorm(D[self.xx < -60.]),
                    ey_min=EPS*ey[band].min(),ey_max=EPS*ey[band].max(),
                    syy_min_MPa=FT*yy[band].min(),syy_max_MPa=FT*yy[band].max(),
                    shear_max_MPa=FT*maxnorm(xy[band]),gamma_max=EPS*maxnorm(gamma[band]),
                    elastic_G=energy*scale,surface_G=surface*scale,
                    peak_opening_error=opening/WC-self.kappa*self.peak*(self.a/self.a_ref)*D[self.d0],
                    elastic_balance=abs(energy*scale-.5*delta*FT*s/GF))

    def candidate(self, damage):
        """Direct Gauss evaluation versus Q1 interpolation of the analytical lift.
        For the free test at nu>0 the candidate intentionally has uy=0.
        """
        if self.bc == "clamp":
            raise ValueError("clamp is not an analytical-lift test")
        z = self.seed(damage)
        if self.bc == "free":
            z[:self.nn] *= 1-self.nu**2
            z[self.nn:2*self.nn] = 0
        out={}
        for label,exact in (("continuous",self.exact(damage)),("interpolated",None)):
            m=self.measures(z,np.zeros(self.nn),exact)
            out[label]={k:m[k] for k in ("Ru","KKT","active_Rd","center_Rd","top_traction_MPa",
                                         "s","elastic_G","surface_G","column_balance")}
        return out

    def info(self):
        return dict(b=self.b,H=self.H,H_b=self.H/self.b,bc=self.bc,nu=self.nu,
                    n=self.n,h_b=self.h/self.b,hy_b=self.y[1]/self.b,gauss=self.gauss,
                    model=self.model,nodes=self.nn,elements=self.quad_shape[0],
                    a0=self.a,intact_compliance=self.baseline/E,critical_s=self.nucleation)


def path(strip, targets, irreversible=True, audit=False):
    """Continue from the analytic seed, correcting the previous converged state.
    Hold the same history at any Newton backtracking or predictor reset.
    """
    z=None
    prev=0.
    out=strip.info()
    log=[]
    if strip.bc!="clamp":
        out["lift_d05"]=strip.candidate(.5)
    # The symmetric intact segment up to the homogeneous peak has exact linear work.
    s0=strip.peak
    delta0=strip.baseline*s0*EPS
    ext=.5*FT*s0*delta0/GF
    traction_area=0.
    w0=0.
    for d in targets:
        prior=np.zeros(strip.nn) if z is None or not irreversible else z[2*strip.nn:].copy()
        init=strip.seed(d) if z is None else z+strip.seed(d)-strip.seed(prev)
        trial="predictor"
        try:
            z,its=strip.solve(d,init,prior)
        except ArithmeticError as exc:
            # At nonsmooth switches, bisect from the previous converged state.
            # The midpoint is used only as a predictor, never as new history.
            if z is None:
                raise
            mid=.5*(prev+d)
            tmp,it0=strip.solve(mid,z+strip.seed(mid)-strip.seed(prev),prior)
            z,its=strip.solve(d,tmp+strip.seed(d)-strip.seed(mid),prior)
            its+=it0
            trial="bisected_"+exc.args[0][0]
        prev=d
        m=strip.measures(z,prior)
        if max(m["Ru"],m["KKT"],m["active_Rd"],m["center_Rd"],m["neg_Rd"])>1.e-7:
            raise ArithmeticError(("failed original equations",strip.info(),d,m))
        if strip.bc!="clamp":
            ext+=.5*FT*(m["s"]+s0)*(m["delta_mm"]-delta0)/GF
            traction_area+=.5*FT*(m["s"]+s0)*(m["w_mm"]-w0)/GF
            m.update(work_G=ext,dissipation_G=ext-m["elastic_G"],area_G=traction_area)
            s0,delta0,w0=m["s"],m["delta_mm"],m["w_mm"]
        if d == .5 and audit:
            full=strip.reflection_test(z,prior)
            tangent=strip.tangent_test(z)
            if max(full["full_Ru"],full["full_KKT"],full["full_center"],
                   abs(full["full_s"]-m["s"]))>1.e-7:
                raise ArithmeticError(("full-domain residual",full))
            if max(tangent["relative_mech"],tangent["relative_phase"])>2.e-6:
                raise ArithmeticError(("mixed tangent",tangent))
            out["full_d05"],out["tangent_d05"]=full,tangent
        log.append(dict(d0=d,newton=its,init=trial,**m))
    out.update(irreversible=irreversible,steps=log)
    return out


LEVELS = (.05,.10,.20,.30,.40,.50,.60,.70,.75,.80,.85,.875,.90)
CORE = (("free",0.),("confined",.2),("free",.2))
ARCHIVE = Path(__file__).with_suffix(".json")


def runs():
    for n in (8,16,32,64):
        for b in (5.,10.):
            for bc,nu in CORE:
                yield "main", Strip(b,nu,bc,n), LEVELS, True
    for b in (5.,10.):
        for nu in (.1,.3,.4,.49):
            for bc in ("free","confined"):
                yield "poisson", Strip(b,nu,bc,32), LEVELS[:10], True
        for height in (5.,20.):
            yield "height", Strip(b,.2,"free",32,H=height), LEVELS[:10], True
        for n in (8,16,32):
            yield "grip", Strip(b,.2,"clamp",n), LEVELS[:10], True
        for model in ("V","Veff"):
            yield "variational", Strip(b,.2,"confined",32,model=model), LEVELS, True
    for gauss in (2,4,6):
        for bc in ("free","confined"):
            yield "integration", Strip(5.,.2,bc,16,gauss=gauss), LEVELS[:10], True
    for nu in (.2,.49):
        yield "increment", Strip(5.,nu,"free",32), tuple(i/40 for i in range(1,33)), True
        yield "history_off", Strip(5.,nu,"free",32), LEVELS[:10], False
    # On the near-incompressible free path the coarse .90 -> .925 step
    # strained the Newton line search. Retain the smaller verified increments.
    for nu in (.2,.49):
        yield "extension", Strip(5.,nu,"free",32), LEVELS+(.91,.92,.925,.93,.94,.95), True


def results():
    rows=[]
    for purpose,strip,targets,irrev in runs():
        print(purpose,strip.b,strip.H,strip.nu,strip.bc,strip.model,strip.n,strip.gauss,flush=True)
        p=path(strip,targets,irrev,audit=(purpose in ("main","grip","variational")))
        rows.append(dict(purpose=purpose,**p))
    return dict(python=sys.version.split()[0],numpy=np.__version__,scipy=scipy.__version__,
                skfem=skfem.__version__,L=L,E=E,ft=FT,Gf=GF,wc=WC,thickness_mm=1.,
                scheme="Q1 displacement and Q1 damage, independent; nx within each half-band = n",
                units="mm, MPa, N. Nominal tractions. Energy per fracture area / Gf.",
                bcs="axial displacement end grips, d=0 at ends, damage natural elsewhere, "
                    "free long sides except confined (uy=0); clamp also fixes left uy",
                control="impose only d(0,0); unknown uniform axial end displacement, centre "
                        "phase equilibrium retained; quarter symmetry, half-height for clamp",
                history="nodal d >= previous converged d, or d >= 0 for history_off",
                residuals="Ru=max free nodal force/(ft*modeled height); Rd=dR/(2Gf/(pi*b) "
                          "* lumped nodal area); KKT=max abs min(d-lower,Rd)",
                metrics="section: y-averages at Gauss abscissae; column_balance: axial column "
                        "mean vs reaction, normalized by ft; strain and syy, shear extrema: "
                        "|x|<pi*b/2 at Gauss points; transverse_d: max y-range over x nodes; "
                        "grip_d: max for x<-60. Lift at d0=.5 always uses constrained candidate.",
                work="trapezoid over continuation, with homogeneous intact leg except clamp "
                     "where no work or opening area is assigned; no extrapolation to d0=1",
                paths=rows)


def check():
    """Light recomputation including reflection, original equations and FD tangent."""
    saved=json.loads(ARCHIVE.read_text())
    for bc,nu in CORE:
        row=next(r for r in saved["paths"] if r["purpose"]=="main" and r["n"]==16
                 and r["b"]==5. and r["nu"]==nu and r["bc"]==bc)
        replay=path(Strip(5.,nu,bc,16),LEVELS[:6],audit=True)
        for a,b in zip(row["steps"][:6],replay["steps"],strict=True):
            for k in ("d0","s","w_wc","transverse_d","surface_G","elastic_G",
                      "syy_min_MPa","syy_max_MPa","shear_max_MPa"):
                if abs(a[k]-b[k])>2.e-7:
                    raise ArithmeticError((bc,nu,k,a[k],b[k]))
        print("verified",bc,nu, len(replay["steps"]))


if __name__=="__main__":
    if sys.argv[1:]==["--check"]:
        check()
    elif len(sys.argv)==1:
        data=results()
        ARCHIVE.write_text(json.dumps(data,allow_nan=False)+"\n")
    else:
        raise SystemExit("Use no arguments to regenerate plane_stress.json or --check to replay.")
