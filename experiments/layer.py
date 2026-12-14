"""Fixed-mesh observations, load reconstruction and parameter derivatives.
No finite element balance is imposed in Level A. Run as python -m experiments.layer.
"""
import json
from math import factorial, pi
from pathlib import Path
import numpy as np
from scipy.optimize import brentq, minimize_scalar
from .endpoint import interpolate


def grid(n):
    t = np.arange(n+1)*(pi/(2*n))
    s,c = np.sin(t), np.cos(t)
    c[-1] = 0.
    return s,c


def sample(n,z,k=1):
    """Fixed-grid jet through order k. Expand in the relative increment dz/z."""
    if not (n >= 1 and 0 < z <= 1):
        raise ValueError("positive partial integrity required")
    s,c = grid(n)
    y = np.hypot(s,z*c)
    p = z / (y[:-1]*y[1:])
    a = (z*c/y)**2
    coeff = [np.ones_like(a)]
    # (1+2ax+ax²)f'=-a(1+x)f
    for j in range(k):
        coeff.append(-a*((2*j+1)*coeff[j]+j*coeff[j-1])/(j+1))
    jet = []
    last = 0.
    for j in range(k+1):
        prod = sum(coeff[m][:-1]*coeff[j-m][1:] for m in range(j+1))
        term = np.mean(p*(prod+last))*factorial(j)/z**j
        jet.append(float(term - (z if j==0 else int(j==1))))
        last = prod
    return jet


def enriched(n,z):
    """Exact element reconstruction in the affine coordinates (sin² t,y²).
    Return opening, total crack surface, and the fixed-z opening derivative.
    Angular differences use atan2(det,dot), also at both boundary nodes.
    """
    s,c = grid(n)
    H = pi/(2*n)
    dot = s[:-1]*s[1:]+z*z*c[:-1]*c[1:]
    cross = z*np.sin(H)
    angle = np.arctan2(cross,dot)
    rate = np.sin(H)*(dot-2*z*z*c[:-1]*c[1:])/(dot**2+cross**2)
    c2 = H/2 + np.sin(H)*(c[:-1]*c[1:]-s[:-1]*s[1:])/2
    surface = 2/pi*np.sum(2*(1-z*z)*c2-z*(angle-H*z))
    return [float(2/pi*np.sum(angle-H*z)),float(surface),float(2/pi*np.sum(rate-H))]


def fold(n,lam,g):
    def f(x):
        return lam+g*sample(n,x)[1]
    return brentq(f,1e-11/n,1.,xtol=1e-16)


def roots(n,lam,u,g=1.,tol=1e-15):
    # The split uses the isolated maximum. Each crossing has opposite signs.
    t = fold(n,lam,g)
    def r(x):
        return lam*x+g*sample(n,x,0)[0]-u
    return [brentq(r,a,b,xtol=tol) for a,b in [(1e-11/n,t),(t,1.)]]


def branch(n,l,u,g=1.):
    zs = roots(n,l,u,g)
    h = min(1e-6,abs(1-u)*1e-4)
    fd = (np.array(roots(n,l,u,g+h))-np.array(roots(n,l,u,g-h)))/(2*h)
    exact = (g-u)/(g-l)
    row = dict(N=n,lam=l,U=u,g=g,continuum=exact,continuum_dg=(u-l)/(g-l)**2,roots=[])
    for x,d in zip(zs,fd):
        w,s = sample(n,x)
        row["roots"].append(dict(z=x,Nz=n*x,W=w,Wz=s,dg=-w/(l+g*s),
            inverse_slope=1/abs(l+g*s),fd=float(d),step=h,residual=abs(l*x+g*w-u)))
    return row


def paths():
    for n in [32,128,512,2048,8192,16384,65536]:
        H = pi/(2*n)
        for q in [.5,2/3,.8,1.,1.25]:
            z = H**q
            jet = sample(n,z,4)
            err = [jet[0]-(1-z),jet[1]+1,*jet[2:]]
            yield dict(N=n,q=q,z=z,W=jet[0],errors=err,
                scaled=[e*z**(j+2)/H**2 for j,e in enumerate(err)],
                exact_basis=enriched(4,z),gauss2=float(interpolate(n,z,2)))


def folds():
    for n in [32,128,512,2048,16384,65536]:
        H = pi/(2*n)
        for l in [.5,.95]:
            t = fold(n,l,1.)
            w,d,dd = sample(n,t,2)
            pred = H**(2/3)/(8*(1-l))**(1/3)
            yield dict(N=n,lam=l,z=t,ratio=t/pred,peak=l*t+w,
                       deficit_ratio=(1-l*t-w)/(1.5*(1-l)*pred),slope=l+d,curvature=dd)


def inverse(n=128,l=.5,u=.9,target=.24):
    data=[]
    truth=(u-l*target)/(1-target)
    for j in range(2):
        def loss(g):
            return .5*(roots(n,l,u,g)[j]-target)**2
        x=roots(n,l,u)[j]
        w,s=sample(n,x)
        grad=-(x-target)*w/(l+s)
        step=1-.1*grad
        opt=minimize_scalar(loss,bounds=(.99,1.05),method='bounded',options=dict(xatol=1e-12))
        data.append(dict(branch=j,N=n,g_true=truth,obs=target,grad=grad,J=loss(1.),
                         g_step=step,J_step=loss(step),g_fit=opt.x,J_fit=opt.fun))
    return data


def outputs():
    fixed = [branch(n,.5,.9) for n in (32,128,512,2048)]
    moving=[]
    for n in [128,512,2048,8192,16384,65536]:
        z=(pi/(2*n))**(2/3)
        moving.append(branch(n,.95,.95*z+sample(n,z,0)[0]))
    n,l=128,.5
    sol=roots(n,l,.9)
    tolerance=[]
    for t in (1e-3,1e-5,1e-8,1e-12):
        for j,x in enumerate(roots(n,l,.9,tol=t)):
            w,s=sample(n,x)
            tolerance.append(dict(tol=t,index=j,root_error=abs(x-sol[j]),res=abs(l*x+w-.9),
                                  dg=-w/(l+s)))
    return dict(fixed=fixed,moving=moving,folds=list(folds()),paths=list(paths()),
                inverse=inverse(),tolerance=tolerance)


if __name__=="__main__":
    out=outputs()
    Path(__file__).with_suffix(".json").write_text(json.dumps(out,indent=2,allow_nan=False)+"\n")
    print(out["moving"][-2],out["inverse"])
