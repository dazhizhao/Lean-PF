"""Level B: exactly condensed 1D bar, then continuous P1 damage.

Units: s=sigma/ft, g=Gf/G0, U=Delta*ft/(2G0), y=1-d. Symmetric
half-bar 0<=x/b<=pi, H=pi/(2N), lambda=.5, a0=4g. y=1 at the outer
end. k is the first intact node, fixed to N unless testing support changes.
P/G0 = g*S + U**2/Q includes both halves. Its envelope derivative is 2s.
Run from the project root with .venv/bin/python -m experiments.stationary.
"""
from dataclasses import dataclass
from pathlib import Path
import json
import numpy as np
from scipy.optimize import brentq, root
from scipy.linalg import solve_banded

LAM = 0.5
A = 4.0


def assemble(value, l, r, ll, lr, rr, compact=False):
    """Scatter first and second element derivatives including the last node."""
    grad = np.r_[l,0.] + np.r_[0.,r]
    diag = np.r_[ll,0.]+np.r_[0.,rr]
    K = (diag,lr) if compact else np.diag(diag)+np.diag(lr,1)+np.diag(lr,-1)
    return value.sum(), grad, K


@dataclass
class Bar:
    N: int

    @property
    def H(self):
        return np.pi/(2*self.N)

    def surface(self, y, compact=False):
        l,r = y[:-1],y[1:]
        a = 2/self.H**2
        b = np.ones_like(l)
        return assemble(1-(l*l+l*r+r*r)/3+(l-r)**2/self.H**2,
                        a*(l-r)-(2*l+r)/3, a*(r-l)-(l+2*r)/3,
                        b*(a-2/3),-b*(a+1/3),b*(a-2/3),compact)

    def compliance(self, y, g, compact=False):
        l,r = y[:-1],y[1:]
        p = g/(l*r)
        return assemble(p-g,-p/l,-p/r,2*p/l**2,p/(l*r),2*p/r**2,compact)

    def data(self, Y, g):
        """Y contains the k inner nodes. Tail elements are intact."""
        y = np.r_[Y,1.]
        S,D,B = self.surface(y)
        P,q,C = self.compliance(y,g)
        return S/self.N, LAM+P/self.N, D/self.N, q/self.N, B/self.N, C/self.N

    def stationary(self,z,g=1.,k=None,guess=None,tol=1e-11):
        """Peak continuation. Eliminate r by the centre stationarity row."""
        k = self.N if k is None else k
        if guess is None:
            t = np.arange(1,k)*np.pi/(2*k)
            guess = np.sqrt(z*z*np.cos(t)**2+np.sin(t)**2)

        def inner(u):
            _,_,D,q,B,C = self.data(np.r_[z,u],g)
            r = g*D[0]/q[0]
            L = g*B-r*C
            return (g*D-r*q)[1:-1], L[1:-1,1:-1] - np.outer(q[1:-1]/q[0],L[0,1:-1])

        sol = root(inner,guess,jac=True,tol=tol)
        Y = np.r_[z,sol.x]
        _,Q,D,q,_,_ = self.data(Y,g)
        r = g*D[0]/q[0]
        if r <= 0 or not np.isfinite(r) or np.max(abs(sol.fun)) > max(1e-9,10*tol):
            raise ArithmeticError((self.N,k,z,g,sol.message,np.max(abs(sol.fun))))
        return Y, np.sqrt(r), Q*np.sqrt(r)

    def objective(self,Y,g,U):
        S,Q,D,q,B,C = self.data(Y,g)
        s = U/Q
        F = g*D-s*s*q
        K = g*B-s*s*C+2*s*s/Q*np.outer(q,q)
        # The intact element to the right of the front contributes
        # g*(s^2-1)/N to the derivative at the first intact node.
        if len(Y)<2*self.N:
            F[-1] += g*(s*s-1)/self.N
        return g*S+U*s,F[:-1],K[:-1,:-1],s,F[-1]

    def root_at_load(self,guess,g,U,tol=1e-11):
        def residual(Y):
            _,F,K,_,_ = self.objective(Y,g,U)
            return F,K
        sol = root(residual,guess,jac=True,tol=tol)
        if np.max(abs(sol.fun))>max(1e-9,10*tol) or not np.isfinite(sol.x).all():
            raise ArithmeticError((self.N,g,U,sol.message))
        return sol.x

    def residual_g(self,Y,g,U):
        _,Q,_,q,_,_ = self.data(Y,g)
        s=U/Q
        _,F,_,_,_ = self.objective(Y,g,U)
        s_g = -s*(Q-LAM)/(Q*g)
        return F/g - 2*s*s_g*q[:-1],s_g

    def diagnose(self,Y,g,U):
        """Symmetric tangent on free coordinates and odd modes on the full bar.

        Odd eigenvalues are for antisymmetric variations on the half-bar
        with zero central trace, in the same nodal norm. An odd direction
        is not necessarily admissible under irreversibility.
        """
        S,Q,_,q,B,C = self.data(Y,g)
        E,F,K,s,tip = self.objective(Y,g,U)
        e,v = np.linalg.eigh(K)
        odd = g*B[1:-1,1:-1]-s*s*C[1:-1,1:-1]
        eigen_odd = np.linalg.eigvalsh(odd)
        # A nonpositive perturbation of y is one-sided admissible.
        injury = np.minimum(v[:,0]*np.sign(v[0,0]),0)
        injury2 = np.maximum(v[:,0]*np.sign(v[0,0]),0)
        rayleigh = min(a@K@a/(a@a) for a in (injury,injury2) if a@a>1e-14)
        Fg,sg = self.residual_g(Y,g,U)
        yg = np.linalg.solve(K,-Fg)
        sy = -s/Q*q[:-1]
        adj = np.linalg.solve(K.T,sy)
        # U is the continuation load, g fixed.
        yU = np.linalg.solve(K,2*s/Q*q[:-1])
        dg = 1e-5
        samples = []
        for gp in (g-dg,g+dg):
            state = self.root_at_load(Y,gp,U)
            if np.linalg.norm(state-Y,np.inf)>1e-2:
                raise ArithmeticError("FD branched")
            samples.append(self.objective(state,gp,U)[3])
        return dict(N=self.N,k=len(Y),g=g,U=U,z=Y[0],s=s,Q=Q,energy=E,surface=g*S,
                    W=(U-LAM*s)/g,residual=np.max(abs(F)),front_grad=tip,
                    kkt_pristine=max(0.,tip,np.max(abs(F)),np.max(Y-1),-np.min(Y)),
                    min_dy=np.min(np.diff(np.r_[Y,1.])),eig_even=e[0],
                    neg_even=int(np.count_nonzero(e < 0)),eig_odd=eigen_odd[0],
                    cond_K=np.max(abs(e))/np.min(abs(e)),unilateral_trial=rayleigh,
                    dz_dg=yg[0],ds_dg=sg+sy@yg,adj=sg-adj@Fg,
                    fd=(samples[1]-samples[0])/(2*dg),dU_dz=1/yU[0],
                    max_dy_dU=np.max(yU),min_dy_dU=np.min(yU))


    def moving(self,s):
        """Solve the free damage equations at prescribed traction with y_N=1.

        The dead-load Hessian is banded. Differentiate at *fixed N*, then
        combine partial derivatives to get ds/dg at the moving root's U.
        This continuation uses the branch near the analytic profile.
        """
        def jet(y,g=1.):
            S,D,(d,e)=self.surface(y,compact=True)
            P,q,(a,b)=self.compliance(y,g,compact=True)
            off=(g*e-s*s*b)[:-1]
            J=np.array([np.r_[0.,off],(g*d-s*s*a)[:-1],np.r_[off,0.]])
            return (g*S-s*s*P)/self.N,(g*D-s*s*q)[:-1],J,P/self.N,q[:-1]/self.N

        t=np.arange(self.N+1)*self.H
        y=np.sqrt(s*s*np.cos(t)**2+np.sin(t)**2)
        for _ in range(20):
            _,F,K,_,_=jet(y)
            dy=solve_banded((1,1),K,-F)
            y[:-1]+=dy
            if np.max(abs(dy))<5e-13:
                break
        else:
            raise ArithmeticError(('Newton failed',self.N,s,np.max(abs(dy))))
        phi,F,K,P,q=jet(y)
        if not np.all(np.diff(y)>0) or np.min(y)<=0:
            raise ArithmeticError("Invalid profile")
        ys=solve_banded((1,1),K,2*s*q*self.N)
        W=s*P
        Ws=P+s*(q@ys)
        _,Fg,_,Pg,_=jet(y,1+1j*1e-23)
        yg=solve_banded((1,1),K,-Fg.imag/1e-23)
        Wg=s*(Pg.imag/1e-23+q@yg)
        return dict(N=self.N,s=s,z=y[0],W=W,U=LAM*s+W,Ws=Ws,Wg=Wg,
                    ds_dg=-Wg/(LAM+Ws),state_coeff=(W-1+s)*s**2/self.H**2,
                    slope_coeff=-(Ws+1)*s**3/self.H**2,
                    energy_coeff=(phi-(1-s)**2)*s/self.H**2,
                    residual=np.max(abs(F))/self.N)

    def scan(self,k=None):
        """Numerical enumeration by centre-value continuation and bracketing."""
        zs = np.r_[np.geomspace(1e-6,.1,60,endpoint=False),np.linspace(.1,.999,70)]
        def U(z): return self.stationary(z,k=k)[2]
        values=np.array([U(z) for z in zs])
        rows=[]
        for load in (.9,.95):
            for idx in np.where(np.diff(np.sign(values-load))!=0)[0]:
                z=brentq(lambda x: U(x)-load,zs[idx],zs[idx+1],xtol=2e-14)
                Y,s,u = self.stationary(z,k=k)
                rows.append(self.diagnose(Y,1.,load))
        return dict(N=self.N,curve=np.c_[zs,values].tolist(),roots=rows)


def endpoint(N):
    """Jacobian of the regularized interior residual at z=0, scaled by H/B."""
    H = np.pi/(2*N)
    B = 2+H*H/3
    c = (2-2*H*H/3)/B
    th = np.arccos(c)
    y1 = np.sin(th)/np.sin(N*th)
    kappa = np.sqrt(B)*y1/H
    return dict(N=N,W=np.sqrt(B)/(H*N),jac_min=2*(c-np.cos(np.pi/N)),
                ds_dz=kappa,dU_dz=kappa*((c/2-np.sin(th)/np.tan(N*th))/(N*y1*y1)-1+LAM))


def moving_scan(cls):
    return [cls(n).moving((np.pi/(2*n))**(2/3)) for n in [32,128,512,2048,8192,16384]]


def results():
    Ns = [8,16,32,64,128]
    return dict(lam=LAM,half_length_over_b=np.pi,model='B',endpoint=[endpoint(n) for n in Ns],
                continuation=[Bar(n).scan() for n in Ns],moving=moving_scan(Bar))


if __name__=='__main__':
    data=results()
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,allow_nan=False)+'\n')
    for row in data['continuation']:
        print(row['N'], np.max(np.array(row['curve'])[:,1]))
        for r in row['roots']:
            print(' '.join(f'{k}={v:.7g}' for k,v in r.items()))
