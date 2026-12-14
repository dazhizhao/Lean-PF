"""Level C: P1 displacement AND P1 damage (see stationary.py for units).

Free damage coordinates are y=1-d; a nodal upper obstacle encodes history.
Mechanics uses arithmetic element average omega, and no residual stiffness.
Run from the project root with .venv/bin/python -m experiments.coupled.
"""
from dataclasses import dataclass
from pathlib import Path
import json
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.optimize import brentq, root
from functools import lru_cache
from experiments.stationary import A, LAM, Bar, assemble, moving_scan


@lru_cache(None)
def quadrature(order):
    x,w=leggauss(order)
    return (1-x)/2, (1+x)/2, w/2


@dataclass
class Coupled(Bar):
    order:int=12

    def material(self,y,g):
        """Average omega and its exact first/second derivatives for this quadrature."""
        l,r,w = quadrature(self.order)
        v = y[:-1,None]*l + y[1:,None]*r
        a = A*g
        D = a+(1-a)*v*v
        omega = v*v/D
        d = 2*a*v/D**2
        dd = 2*a*(a-3*(1-a)*v*v)/D**3
        return omega@w,d@(w*l),d@(w*r),dd@(w*l*l),dd@(w*l*r),dd@(w*r*r)

    def compliance(self,y,g,compact=False):
        o,l,r,ll,lr,rr=self.material(y,g)
        m=1/(A*o*o)
        return assemble((1/o-1)/A,-m*l,-m*r,
                        m*(2*l*l/o-ll),m*(2*l*r/o-lr),m*(2*r*r/o-rr),compact)

    def residual_g(self,Y,g,U):
        # At fixed state. Complex-step derivative of the analytic quadrature residual.
        _,F,_,s,_=self.objective(Y,g+1e-24j,U)
        return F.imag/1e-24,s.imag/1e-24

    def mechanics(self,Y,g,U):
        """Solve P1 mechanics at fixed nodal integrity, returning interior DOFs."""
        y=np.r_[Y,np.ones(2*self.N+1-len(Y))]
        c=1/self.material(y,g)[0]
        return U*c.cumsum()[:-1]/c.sum()

    def pair(self,V,Y,g,U):
        """Independent displacement and damage DOFs, joint residual and tangent."""
        n = 2*self.N
        k = len(Y)
        w = A*self.N
        y = np.r_[Y,np.ones(n+1-k)]
        dv = np.diff(np.r_[0.,V,U])
        o,l,r,ll,lr,rr = self.material(y,g)
        el = assemble(*(w*dv**2*b for b in (o,l,r,ll,lr,rr)))
        surf = self.surface(y)
        energy,Fy,Kyy = [f+g*s/self.N for f,s in zip(el,surf)]
        axial = w*o*dv
        Fv = -2*np.diff(axial)
        diag = (o[1:]+o[:-1])
        off = -np.diag(o[1:-1],1)
        Kvv = 2*w*(np.diag(diag)+off+off.T)
        Kyv = -2*w*np.diff((np.diag(l*dv) + np.diag((r*dv)[:-1],-1))[:k,:],axis=1)
        F = np.r_[Fv,Fy[:k]]
        K = np.block([[Kvv,Kyv.T],[Kyv,Kyy[:k,:k]]])
        return energy,F,K,axial

    def mixed(self,Y0,g,U):
        """Full nodal solve at fixed front with perturbed initial guesses."""
        nv = 2*self.N-1
        V0 = self.mechanics(Y0,g,U)
        init = np.r_[V0*1.001,Y0*.999]
        def res(x):
            _,F,K,_ = self.pair(x[:nv],x[nv:],g,U)
            return F,K
        sol=root(res,init,jac=True,tol=1e-11)
        V,Y = sol.x[:nv],sol.x[nv:]
        E,F,K,axial = self.pair(V,Y,g,U)
        if not sol.success or np.max(abs(F))>1e-9:
            raise ArithmeticError(sol.message)
        schur = K[nv:,nv:]-K[nv:,:nv]@np.linalg.solve(K[:nv,:nv],K[:nv,nv:])
        _,_,Kg,s,_=self.objective(Y,g,U)
        vals = np.linalg.eigvalsh(K)
        # Cauchy-Riemann difference quotient, evaluated at fixed V,Y.
        step = 1e-24
        _,Fg,_,ag = self.pair(V,Y,g+1j*step,U)
        Fg,sg = Fg.imag/step, ag[-1].imag/step
        # Rightmost traction is the observable. Its state derivative is
        # computed directly from the element, independent of Schur reduction.
        sy = np.zeros_like(F)
        y = np.r_[Y,np.ones(2*self.N+1-len(Y))]
        o,l,_,_,_,_=self.material(y[-2:],g)
        sy[nv-1]=-A*self.N*o[0]
        if len(Y)==2*self.N:
            sy[-1]=A*self.N*l[0]*(U-V[-1])
        xg = np.linalg.solve(K,-Fg)
        adj = np.linalg.solve(K.T,sy)
        v = np.sin(np.arange(len(F))+1.)
        Fv = res(sol.x+1j*step*v)[0].imag/step
        return dict(N=self.N,k=len(Y),U=U,g=g,energy=E,s=s,
                    state_change=np.max(abs(Y-Y0)),stress_spread=np.ptp(axial),
                    mixed_residual=np.max(abs(F)),schur_error=np.max(abs(Kg-schur)),
                    tangent_error=np.max(abs(Fv-K@v)),eig_min=vals[0],
                    cond=np.max(abs(vals))/np.min(abs(vals)),
                    ds_dg=sg+sy@xg,adj=sg-adj@Fg,dz_dg=xg[nv],nfev=sol.nfev)

    def minimize_step(self,U,prev,mode,tol=1e-9,g=1.):
        """Box Newton minimization with monotone energy backtracking.

        Full step: solve joint tangent. Alternating: solve mechanics exactly
        and minimize damage on the box at fixed V. Stop by projected gradient,
        including reaction balance, rather than a small change in the iterate.
        """
        nv = 2*self.N-1
        V = self.mechanics(prev,g,U)
        Y = prev.copy()
        start = self.pair(V,Y,g,U)[0]
        limit = 500 if mode=='joint' else 5000
        regularized=0
        damage_steps=0
        for i in range(limit):
            if mode=='alternating':
                V=self.mechanics(Y,g,U)
            for j in range(1 if mode=='joint' else 40):
                energy,F,K,axial=self.pair(V,Y,g,U)
                Fy=F[nv:]
                pg = Y-np.clip(Y-Fy,0,prev)
                norm=max(np.max(abs(pg)),np.max(abs(F[:nv])))
                if norm<=tol:
                    active = np.where(prev-Y < 1e-11)[0]
                    free = np.where((prev-Y>=1e-11) & (Y>1e-11))[0]
                    _,_,schur,s,_ = self.objective(Y,g,U)
                    ev = np.linalg.eigvalsh(schur[np.ix_(free,free)])
                    indices = np.flatnonzero(Y<1-1e-10)
                    return Y, dict(U=U,g=g,z=Y[0],stress=s,energy=energy,start_energy=start,
                                   front=int(indices[-1]+1) if len(indices) else 0,
                                   steps=i,damage_steps=damage_steps,shifts=regularized,
                                   kkt=norm,stress_spread=np.ptp(axial),
                                   active_count=len(active),max_healing=np.max(Y-prev),
                                   eig_free=ev[0] if len(ev) else None,
                                   strict_upper=int(np.count_nonzero(Fy[active]<-10*tol)))
                if mode=='alternating' and np.max(abs(pg))<=tol/5:
                    break
                if mode == 'joint':
                    # Solve the bound-constrained local quadratic rather than
                    # clipping a mechanical increment after solving it.
                    p,changed=box_direction(K,F,Y,prev)
                    regularized+=changed
                else:
                    free = ~(((Y>=prev-1e-13)&(Fy<=0))|((Y<=1e-13)&(Fy>=0)))
                    tangent=K[nv:,nv:][np.ix_(free,free)]
                    if not tangent.size:
                        break
                    try:
                        np.linalg.cholesky(tangent)
                    except np.linalg.LinAlgError:
                        tangent += (1e-2-np.linalg.eigvalsh(tangent)[0])*np.eye(len(tangent))
                        regularized+=1
                    p=np.zeros_like(F)
                    p[nv:][free]=np.linalg.solve(tangent,-Fy[free])
                    p[nv:]=np.clip(Y+p[nv:],0,prev)-Y
                    if p@F>=0:
                        p=-np.r_[np.zeros(nv),pg]
                alpha=1.
                while alpha>1e-12:
                    W=V+alpha*p[:nv]
                    X=np.clip(Y+alpha*p[nv:],0,prev)
                    if self.pair(W,X,g,U)[0]<=energy+1e-4*alpha*(p@F)+2e-14:
                        break
                    alpha*=.5
                else:
                    raise ArithmeticError(('backtrack failed',U,i,norm))
                V,Y=W,X
                damage_steps+=1
        raise ArithmeticError(('iteration limit',mode,U,norm))


def box_direction(K,F,Y,prev):
    """Active-set QP for a joint Newton step. Shift only if not SPD."""
    nv=len(F)-len(Y)
    lo,hi=-Y,prev-Y
    changed=0
    try:
        np.linalg.cholesky(K)
    except np.linalg.LinAlgError:
        K = K + (1e-3-np.linalg.eigvalsh(K)[0])*np.eye(len(K))
        changed=1
    down=(lo>=-1e-13)&(F[nv:]>0)
    up=(hi<=1e-13)&(F[nv:]<=0)
    p=np.zeros_like(F)
    for _ in range(4*len(Y)+4):
        active=np.r_[np.zeros(nv,bool),up|down]
        p[nv:][up]=hi[up]
        p[nv:][down]=lo[down]
        free=~active
        rhs=-F[free]-K[np.ix_(free,active)]@p[active]
        p[free]=np.linalg.solve(K[np.ix_(free,free)],rhs)
        Fy=(K@p+F)[nv:]
        nd=(p[nv:]<lo-1e-13) | (down & (Fy>=-1e-13))
        nu=(p[nv:]>hi+1e-13) | (up & (Fy<=1e-13))
        if np.array_equal(down,nd) and np.array_equal(up,nu):
            return p,changed
        down,up=nd,nu
    raise ArithmeticError('active-set direction did not converge')


def off_center(b,Y,prev,U):
    """Relax the entire mesh with only the exterior y values prescribed.
    Mechanics has been solved independently at each state by constant flux.
    """
    n=2*b.N

    def state(X):
        y=np.r_[1.,X,1.]
        S,D,B=b.surface(y)
        P,q,C=b.compliance(y,1.)
        Q=LAM+P/n
        s=U/Q
        K=(B-s*s*C+2*s*s/(Q*n)*np.outer(q,q))/n
        F=(D-s*s*q)/n
        return S/n+s*U,F[1:-1],K[1:-1,1:-1],s

    for i in range(1500):
        E,F,K,s=state(Y)
        pg=Y-np.clip(Y-F,0,prev)
        if np.max(abs(pg))<1e-11:
            break
        p,_=box_direction(K,F,Y,prev)
        alpha=1.
        while alpha>1e-12:
            Z=np.clip(Y+alpha*p,0,prev)
            if state(Z)[0]<=E+1e-4*alpha*(p@F)+2e-14:
                break
            alpha*=.5
        else:
            raise ArithmeticError('off-centre search failed')
        Y=Z
    else:
        raise ArithmeticError('off-centre iteration limit')
    if np.min(Y)<=0:
        raise ArithmeticError('unexpected lower bound')
    free=Y<prev-1e-10
    vals=np.linalg.eigvalsh(K[np.ix_(free,free)])
    # Both sides may now have different displacements and damage.
    o=b.material(np.r_[1.,Y,1.],1.)[0]
    dv=s/(A*b.N*o)
    return dict(iterations=i,energy=E,s=s,profile=Y.tolist(),
                prev_active=int(np.count_nonzero(~free & (Y<1-1e-9))),
                min_multiplier=np.min(-F[~free]),max_healing=np.max(Y-prev),
                eig_min=vals[0],cond=vals[-1]/vals[0],kkt=np.max(abs(pg)),
                displacement_error=abs(dv.sum()-2*U))


def odd_test(b,old,Y,U):
    """Opposite perturbations on the two halves; re-solve mechanics globally.
    Half-bar energies share the same traction but need not share displacement.
    """
    _,_,_,s,_=b.objective(Y,1.,U)
    _,_,_,_,B,C=b.data(Y,1.)
    vals,vecs=np.linalg.eigh((B-s*s*C)[1:-1,1:-1])
    d=np.r_[0.,vecs[:,0]]
    alpha=.5*np.min(np.minimum(old[1:]-Y[1:],Y[1:])/np.abs(d[1:]))
    def energy(a):
        S,Q=np.mean([b.data(Y+t*a*d,1.)[:2] for t in (-1,1)],axis=0)
        return S+U*U/Q
    relax=[]
    if vals[0]<0:
        tail=np.ones(b.N)
        prev=np.r_[tail,old[:0:-1],old,tail]
        for history,upper in ((True,prev),(False,np.ones_like(prev))):
            for a in (-alpha,alpha):
                trial=np.r_[tail,(Y-a*d)[:0:-1],Y+a*d,tail]
                z=off_center(b,trial,upper,U)
                relax.append(dict(history=history,increment=a,**z))
    return dict(N=b.N,U=U,odd=vals[0],alpha=alpha,relaxed=relax,
                prev_margin=np.min(old-Y-abs(alpha*d)),min_y=np.min(Y-abs(alpha*d)),
                change=energy(alpha)-energy(0.))


def end_test(b,k):
    Y,s,U=b.stationary(0.,k=k)
    _,F,K,_,tip=b.objective(Y,1.,U)
    return dict(N=b.N,k=k,U=U,s=s,y1=Y[1],first_drop=b.mechanics(Y,1.,U)[0],
                front_grad=tip,residual=np.max(abs(F)),min_eig=np.linalg.eigvalsh(K)[0],
                min_increase=np.min(np.diff(np.r_[Y,1.])))


def switch(b):
    """Tangents of adjacent active sets at a zero front multiplier."""
    def front(z):
        Y,_,U=b.stationary(z)
        return b.objective(Y,1.,U)[-1]
    z=brentq(front,0.,.2,xtol=1e-14)
    Y,s,U=b.stationary(z)
    rows=[]
    for X in (Y,np.r_[Y,1.]):
        _,F,K,_,_=b.objective(X,1.,U)
        G,sg=b.residual_g(X,1.,U)
        dY=-np.linalg.solve(K,G)
        _,Q,_,q,_,_=b.data(X,1.)
        ds=sg-s/Q*(dY@q[:-1])
        for dg in (-1e-5,1e-5):
            p=b.root_at_load(X,1.+dg,U)
            _,_,_,ss,tip=b.objective(p,1.+dg,U)
            rows.append(dict(k=len(X),residual=np.max(abs(F)),ds_dg=ds,dg=dg,
                             fd=(ss-s)/dg,last_y=p[-1],front_grad=tip,
                             min_eig=np.linalg.eigvalsh(K)[0],
                             feasible=bool(np.max(p)<=1 and np.min(p)>=0 and tip<=0)))
    return dict(N=b.N,U=U,s=s,z=z,probes=rows)


def inverse(b,Y,U):
    """Stationary, fixed-front local branch. The observation comes from a
    continuous traction, independent of the choice of N or quadrature.
    """
    obs=.11
    true_g=(U-LAM*obs)/(1-obs)
    def exact(g): return (g-U)/(g-LAM)
    def state(g):
        sol=b.root_at_load(Y,g,U)
        _,_,_,s,tip=b.objective(sol,g,U)
        if tip>1e-9 or np.max(sol)>=1 or np.min(sol)<=0:
            raise ArithmeticError('invalid KKT state')
        return s
    t=b.diagnose(Y,1.,U)
    grad=(t['s']-obs)*t['ds_dg']
    step=.2
    g1=1-step*grad
    fit=brentq(lambda g: state(g)-obs,.97,1.02)
    sol=b.root_at_load(Y,fit,U)
    eq=b.diagnose(sol,fit,U)
    def loss(s): return .5*(s-obs)**2
    return dict(N=b.N,U=U,obs=obs,true_g=true_g,
                true_grad=(exact(1)-obs)*(U-LAM)/(1-LAM)**2,
                true_J=loss(exact(1)),J=loss(t['s']),grad=grad,step=step,g1=g1,
                true_J1=loss(exact(g1)),J1=loss(state(g1)),estimate=fit,
                J_estimate=loss(eq['s']),odd_estimate=eq['eig_odd'],
                even_estimate=eq['eig_even'])


LOADS=[.5,.51,.55,.65,.75,.85,.9,.95,1.,1.1,1.2,1.3,1.5,1.7]


def path(b,mode,loads=LOADS,tol=1e-9,g=1.):
    Y=np.ones(2*b.N)
    rows=[]
    last_U=last_s=work=0.
    for U in loads:
        Y,r=b.minimize_step(U,Y,mode,tol,g)
        work+=(U-last_U)*(last_s+r['stress'])
        last_U,last_s=U,r['stress']
        r['trapezoid_work']=work
        rows.append(r)
    return dict(N=b.N,mode=mode,tol=tol,g=g,steps=rows)


def tolerance():
    rows=[]
    b=Coupled(16)
    for mode in ('joint','alternating'):
        for tol in (1e-6,1e-9,1e-11):
            def solution(g):
                return path(b,mode,LOADS[:8],tol,g)['steps'][-1]
            delta=1e-5
            at=solution(1.)
            fd=(solution(1+delta)['stress']-solution(1-delta)['stress'])/(2*delta)
            rows.append(dict(N=b.N,mode=mode,tol=tol,delta=delta,fd=fd,**at))
    return rows


def results():
    Ns=[8,16,32,64,128]
    out=dict(model='C',lam=LAM,A=A,half_length_over_b=np.pi,gauss=12,continuation=[],
             mixed=[],inverse=[],odd=[],endpoint=[],switch=[],quadrature=[],paths=[],
             moving=moving_scan(Coupled),tolerance=tolerance())
    for n in Ns:
        b=Coupled(n)
        scans=b.scan()
        out['continuation'].append(scans)
        states={}
        for r in scans['roots']:
            U=r['U']
            Y=b.stationary(r['z'])[0]
            states[U]=Y
            out['mixed'].append(b.mixed(Y,1.,U))
            if n in (16,32):
                for order in (2,4,12,24):
                    q=Coupled(n,order)
                    t=q.diagnose(q.root_at_load(Y,1.,U),1.,U)
                    out['quadrature'].append(dict(order=order,**t))
        out['odd'].append(odd_test(b,states[.9],states[.95],.95))
        if n>=32:
            out['inverse'].append(inverse(b,states[.95],.95))
        out['endpoint'].extend(end_test(b,k) for k in (n,n+1))
        out['switch'].append(switch(b))
        if n<=64:
            out['paths'].append(path(b,'joint'))
        if n<=32:
            out['paths'].append(path(b,'alternating'))
    return out


if __name__=='__main__':
    data=results()
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,allow_nan=False)+'\n')
    for key in ('mixed','odd','endpoint','inverse','tolerance'):
        for r in data[key]:
            print(key,r)
