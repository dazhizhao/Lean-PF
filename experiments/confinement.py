"""Independent confinement checks. Energies per unit G, angular end gap pi*s.

Run with .venv/bin/python -m experiments.confinement. P1 optimization starts
from nonanalytic trial fields, uses no traction formula, and eliminates only
the one-dimensional mechanical equilibrium. It is not a two-field P1 solver.
"""
import json
from pathlib import Path
from math import pi, sin, cos
import numpy as np
import mpmath as mp
from scipy.optimize import minimize, brentq


def continuum(T,k,s):
    assert 0<T<pi and 0<k<=1 and s>=0
    length=(1-k)*T/pi
    if s==0:
        return 0.,float(k==1),T
    if s<=length:
        return s*s/length,s/length,T
    if s>=1:
        return (T+2/np.tan(T/2))/pi,0.,pi
    beta=brentq(lambda t:t-k*T*sin(t)/sin(T)-pi*s,T,pi,xtol=1e-14)
    p=sin(beta)/sin(T)
    return (T*(1-k*p*p)+2*(cos(T)-cos(beta))/sin(T))/pi,p,beta


def p1(x,T,k,s):
    """Integral and gradient from exact cell integration for linear v."""
    y=np.r_[1.,x,1.]
    n=len(y)-1
    h=T/n
    a,b=y[:-1],y[1:]
    dv=b-a
    K=h*np.sum(1/(a*b)-k)
    S=np.sum(h*(1-(a*a+a*b+b*b)/3)+dv*dv/h)
    if not np.isfinite(K) or K <= 0:
        raise ArithmeticError("Nonpositive or nonfinite compliance")
    p=pi*s/K
    dS=(2*(2*x-y[:-2]-y[2:])/h-h*(y[:-2]+4*x+y[2:])/3)
    dK=-h*(1/y[:-2]+1/y[2:])/x**2
    return (S+pi*s*p)/pi,(dS-p*p*dK)/pi,p


def tangent(x,T,k,s):
    h=T/(len(x)+1)
    y=np.r_[1.,x,1.]
    K=h*np.sum(1/(y[:-1]*y[1:])-k)
    if not np.isfinite(K) or K <= 0:
        raise ArithmeticError("Nonpositive or nonfinite compliance")
    p=pi*s/K
    dK=-h*(1/y[:-2]+1/y[2:])/x**2
    diag=4/h-4*h/3+2*p*p*dK/x
    off=-2/h-h/3-p*p*h/(x[:-1]*x[1:])**2
    return (np.diag(diag)+np.diag(off,1)+np.diag(off,-1)+
            2*p*p/K*np.outer(dK,dK))/pi


def _solve(n, T, k, s, damped):
    t = np.linspace(-1., 1., n+1)[1:-1]
    trials = []
    # A retry keeps the intact trial outside the line search only.
    upper = 1-1e-10 if damped else 1.
    for init in (1-.3*(1-t*t), .15+.85*abs(t)):
        sol = minimize(lambda x: p1(x, T, k, s)[:2], init, method="L-BFGS-B",
                       jac=True, bounds=[(1e-8, upper)]*(n-1),
                       options=dict(maxls=80, maxiter=3500, ftol=1e-15, gtol=1e-10, maxcor=16))
        x = sol.x.copy()
        for _ in range(20 if damped else 8):
            r = p1(x,T,k,s)[1]
            if max(abs(r)) < 1e-12:
                break
            dx = np.linalg.solve(tangent(x,T,k,s),r)
            for j in range(20 if damped else 1):
                y = x-dx*2.**(-j)
                if min(y)>0 and max(y)<1 and max(abs(p1(y,T,k,s)[1]))<max(abs(r)):
                    x = y
                    break
            else:
                break
        w, r, p = p1(x,T,k,s)
        res = max(abs(x-np.clip(x-r,1e-8,1.)))
        eig = np.linalg.eigvalsh(tangent(x,T,k,s))[0]
        if not (np.isfinite([w,p,res,eig,*r]).all() and res <= 1e-9 and
                max(abs(r)) < 1e-9 and eig>0 and min(x)>1e-8 and max(x)<1):
            raise ArithmeticError((n,T,s,sol.message,res,eig))
        trials.append([float(w),float(p),float(res),float(min(x)),float(eig),str(sol.message)])
    energy,stress,beta = continuum(T,k,s)
    w,p,res,v,eig,_ = min(trials)
    return dict(T=T,k=k,s=s,N=n,beta=beta,energy=energy,traction=stress,p1=w,
                p1_traction=p,min_v=v,projected=res,min_eig=eig,gap=w-energy,starts=trials)


def solve(n,T,k,s):
    try:
        return _solve(n,T,k,s,False)
    except (ArithmeticError, np.linalg.LinAlgError) as exc:
        row = _solve(n,T,k,s,True)
        return dict(row, retry=True, reason=str(exc))


def quadrature(frac,q,k):
    """Independent elliptic trajectory, endpoint gap from integrating u'."""
    with mp.workdps(70):
        T=mp.pi*mp.mpf(frac)
        beta=T+(mp.pi-T)*mp.mpf(q)
        k=mp.mpf(k)
        a=mp.cos(beta/2)/mp.cos(T/2)
        b=mp.sin(beta/2)/mp.sin(T/2)
        p=a*b
        def fields(t):
            y2=(a*mp.cos(t))**2+(b*mp.sin(t))**2
            dy2=((b*b-a*a)*mp.sin(t)*mp.cos(t))**2/y2
            du=p*(1/y2-k)
            return du,1-y2+dy2+y2/(1-k*y2)*du**2
        u=2*mp.quad(lambda t:fields(t)[0],[0,T/2])
        e=2*mp.quad(lambda t:fields(t)[1],[0,T/2])
        return dict(T_pi=frac,fraction=q,k=str(k),s=float(u/mp.pi),energy=float(e/mp.pi),
                    gap_error=float(abs(u-(beta-T*k*p))),
                    work_error=float(abs(e-(T*(1-k*p*p)+2*(mp.cos(T)-mp.cos(beta))/mp.sin(T)))))


def comparison():
    rows=[]
    for n in (4,16,64,256,1024):
        # E=G=f=1, l=1/2 on (0,1). Two distinct relaxations of affine strain e=2.
        b=1/n
        a=2/pi
        v2=a/(a+b)
        omega=v2/(v2+(a/b)*(1-v2))
        phase=2*omega+(1-v2)/(pi*b)
        jumps=n*(1/(n+1)-1/(4*(n+1)**2))
        step=2.**(-n)
        rows.append(dict(n=n,b=b,diffuse=phase,micro=.5+jumps,
                         cantor_atom_sum=1-step/4,threshold=1.5))
    return rows


def run():
    rows=[solve(n,r*pi,k,s) for r in (.25,.5,.75)
          for k in (.95,1.) for s in (.15,.5,.85) for n in (16,32,64,128)]
    quad=[quadrature(T,q,k) for T in ('0.1','0.25','0.5','0.95') for q in ('.2','.75','.99')
          for k in ('.9','1')]
    return dict(unit='G=1, pi*s angular displacement, half-width T/2',p1=rows,
                quadrature=quad,relaxation=comparison())


if __name__=='__main__':
    data=run()
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
    print('max projected residual', max(r['projected'] for r in data['p1']))
    print('min, max gap',min(r['gap'] for r in data['p1']),max(r['gap'] for r in data['p1']))
    print('max quadrature error',max(max(r['work_error'],r['gap_error']) for r in data['quadrature']))
