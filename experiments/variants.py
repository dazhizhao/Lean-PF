"""Numerical checks for mesh shifts, element order, energy certificates and inner roots."""
from pathlib import Path
import json
from math import pi
import numpy as np
from scipy.optimize import brentq
from numpy.polynomial.legendre import leggauss
from .stationary import Bar,LAM
from .coupled import Coupled


def inner(c,M=20000):
    """Defect sum, omitting a positive tail <= c³/(15*pi*(M-1)^5)."""
    j=np.arange(M,dtype=float)
    d=np.arctan2(c,c*c+j*(j+1))
    return 1-2/pi*np.sum(d-np.sin(d))


def extended(n,z,order=1,shift=False,grade=1):
    """Half-band Pp y interpolation with composite quadrature, fixed mesh gradient."""
    grid=(np.arange(n+1)/n)**grade
    if shift:
        # Full symmetric element straddling the centre: its two nodal y coincide.
        assert order==grade==1
        grid=np.r_[0.,(np.arange(n)+.5)/n,1.]
    grid*=pi/2
    x=np.linspace(0,1,order+1)
    t=grid[:-1,None]+x*np.diff(grid)[:,None]
    y=np.hypot(np.sin(t),z*np.cos(t))
    dy=z*np.cos(t)**2/y
    if shift:
        y[0,0]=y[0,1]
        dy[0,0]=dy[0,1]
    if order==1:
        inv=1/(y[:,0]*y[:,1])
        rate=-inv*(dy[:,0]/y[:,0]+dy[:,1]/y[:,1])
    else:
        q,w=leggauss(24)
        L=np.ones((order+1,len(q)))
        for i in range(order+1):
            for j in range(order+1):
                if i!=j:
                    L[i]*=((1+q)/2-x[j])/(x[i]-x[j])
        g=y@L
        if g.min()<=0:
            raise ValueError("Nonpositive interpolant")
        inv=(1/g**2)@(w/2)
        rate=(-2*(dy@L)/g**3)@(w/2)
    a=np.diff(grid)*2/pi
    return [float(z*(a@inv-1)),float(a@(inv+z*rate)-1)]


def regularized(z,k,A=4.):
    """Continuous prescribed profile, omega_k=(1-k)*omega+k. Fixed-k partial."""
    v=k*A+(1-k*A)*z*z
    f=(1-k)/(1-k*A)
    return [f*z*(1/np.sqrt(v)-1),f*(k*A/v**1.5-1)]


def estimate(model,n,U,h):
    """Two re-equilibrations on a fixed support. No exact parameter gradient as input."""
    b=model(n)
    exact=(U-LAM)/(1-LAM)**2
    def at(g):
        z=(g-U)/(g-LAM)
        t=np.arange(n)*b.H
        seed=np.hypot(np.sin(t),z*np.cos(t))
        Y=b.root_at_load(seed,g,U)
        S,Q,*_=b.data(Y,g)
        s=U/Q
        gap=g*S+U*s-(g-(g-U)**2/(g-LAM))
        if gap<0 or not np.all((Y>0)&(Y<=1)):
            raise ValueError("Outside the stress certificate")
        err=np.sqrt(gap*g/((g-LAM)*LAM))
        assert abs(s-z)<=err
        return s,err
    sp,ep=at(1+h)
    sm,em=at(1-h)
    bound=(ep+em)/(2*h)+exact*h*h/((1-LAM)**2-h*h)
    return dict(model=model.__name__,N=n,U=U,h=h,fd=(sp-sm)/(2*h),truth=exact,
                error=abs((sp-sm)/(2*h)-exact),bound=bound)


def results():
    studies=[]
    for n in (64,256,1024,4096):
        H=pi/(2*n)
        for z in (H**(2/3),H,H**1.25):
            studies.append(dict(N=n,z=z,p1=extended(n,z),p2=extended(n,z,2),
                        p3=extended(n,z,3),shift=extended(n,z,shift=True),
                        graded=extended(n,z,grade=2),
                        stiffness=regularized(z,z**3/4)))
    rows=[estimate(cls,n,.9,h) for cls in (Bar,Coupled)
          for n in (32,64,128,256) for h in (.01,.025,.05)]
    rho=brentq(lambda c: inner(c)-.9,.01,10)
    graded=[]
    for n in (128,512,2048,8192,32768):
        for gamma in (1,2,3):
            # exponent at the critical moving path of a power-graded mesh
            z=n**(-2*gamma/(gamma+2))
            w,d=extended(n,z,grade=gamma)
            graded.append(dict(N=n,gamma=gamma,z=z,W=w,error=w-1+z,slope_error=d+1))
    return dict(exploratory=studies,graded=graded,certificates=rows,inner_root=rho,
                scaled_index=pi/2*rho,critical_inner=inner(1.))


if __name__=="__main__":
    data=results()
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
    print(data['scaled_index'],data['critical_inner'],data['exploratory'][-3:])
    print(data['certificates'][-1])
