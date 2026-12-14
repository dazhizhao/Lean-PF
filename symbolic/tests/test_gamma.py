"""Algebraic identities and independent regression probes for Phase 3."""
import json
from math import pi,sin,cos
from pathlib import Path
import numpy as np
import sympy as sp
from scipy.optimize import minimize_scalar
from experiments.confinement import continuum,p1,tangent,solve,quadrature,comparison


def test_acf_and_affine_recovery():
    E,G,b,A,R,v,m=sp.symbols('E G b A R v m',positive=True)
    eps=b/sp.pi
    gamma=eps*R/A
    Q=R/sp.pi*(1-v*v)
    field=v*v/(v*v+A/b*(1-v*v))
    assert sp.cancel(gamma*v*v/(gamma*v*v+Q)-field)==0
    assert sp.cancel(G*4*(1-v*v)/sp.pi**2/(4*eps)-G*(1-v*v)/(sp.pi*b))==0
    f=sp.sqrt(2*E*G/(sp.pi*A))
    energy=E*field*m*m/2+G*(1-v*v)/(sp.pi*b)
    opt=energy.subs(v,sp.sqrt(A/(A+b*(E*m/f-1))))
    assert sp.simplify(sp.limit(opt,b,0,dir='+')-f*m+f*f/(2*E))==0
    a=sp.symbols('a',nonnegative=True)
    assert sp.simplify((E*m**2/(2*(1+a))+G*a/(sp.pi*A)
                         -f*m+f**2/(2*E))-(E*m-f*(1+a))**2/(2*E*(1+a)))==0


def cost(l,s):
    return (min(s*s/l,1.) if l>=1 else s*s/l if s<=l else
            1-(1-s)**2/(1-l) if s<1 else 1.)


def test_interval_two_independent_minimizations():
    for l in (.0001,.25,.999,1.,1.01,2.,20.):
        for s in (0.,l,.15,.7,.99,1.,1.5,3.,5.):
            # compactify X as z=(1+X)^-1; for l>1 do not assume convexity
            f=lambda z:1-z+s*s*z/(1+(l-1)*z)
            g=lambda w:(s-w)**2/l+1-max(0.,1-w)**2
            test=min(f(0),f(1),minimize_scalar(f,bounds=(0,1),method='bounded',options={'xatol':1e-13}).fun)
            other=min(g(0),g(s),minimize_scalar(g,bounds=(0,min(1,s)),method='bounded',options={'xatol':1e-13}).fun)
            assert abs(test-cost(l,s))<2e-9 and abs(other-cost(l,s))<2e-9


def test_jacobi_and_turn():
    v,k,e,q,beta,T=sp.symbols('v k e q beta T',positive=True)
    gap=v*v*e*e/(1-k*v*v)+q*q/k-v*v*(e+q)**2
    assert sp.factor(gap-(k*v*v*e-q*(1-k*v*v))**2/(k*(1-k*v*v)))==0
    t=sp.symbols('t',real=True)
    K=sp.symbols('K',real=True)
    u=sp.Function('u')(t)
    dx=sp.diff(u,t)
    boundary=-sp.tan(t)*(u**2+K**2)+2*K*u/sp.cos(t)
    assert sp.trigsimp(dx**2-u**2-(dx+u*sp.tan(t)-K/sp.cos(t))**2-sp.diff(boundary,t))==0
    p=sp.sin(beta)/sp.sin(T)
    s=(beta-T*k*p)/sp.pi
    gamma=(T*(1-k*p*p)+2*(sp.cos(T)-sp.cos(beta))/sp.sin(T))/sp.pi
    assert sp.simplify(sp.diff(gamma,beta)-2*p*sp.diff(s,beta))==0


def test_confined_fem():
    x=np.array([.85,.52,.3,.61,.92])
    delta=np.array([.4,.5,-.2,-.3,.1])
    args=(1.34,.87,.37)
    h=1e-25
    fc,rc,_=p1(x+1j*h*delta,*args)
    np.testing.assert_allclose(fc.imag/h,p1(x,*args)[1]@delta,rtol=1e-11)
    np.testing.assert_allclose(rc.imag/h,tangent(x,*args)@delta,rtol=1e-11)
    probe=solve(32,pi/4,1.,.5)
    assert 0<probe['gap']<.001
    data=json.loads((Path(__file__).parents[2]/'experiments/confinement.json').read_text())
    assert len(data['p1'])==72
    for r in data['p1']:
        assert r['projected']<1e-9 and r['min_eig']>0 and r['gap']>=-1e-11
        assert abs(r['starts'][0][0]-r['starts'][1][0])<1e-10
    assert max(max(r['gap_error'],r['work_error']) for r in data['quadrature'])<1e-60
    assert quadrature('.35','.8','.94')['work_error']<1e-60


def test_confined_threshold_and_relaxation():
    for T in (pi/4,pi/2,3*pi/4):
        e,p,_=continuum(T,1.,.01)
        assert (p>1)==(T<pi/2)
        assert e>1-.99**2
        assert continuum(T,1.,1.)[0]>1
        eta=1e-6
        g,p,_=continuum(T,.92,.3)
        assert abs((continuum(T,.92,.3+eta)[0]-continuum(T,.92,.3-eta)[0])/(2*eta)-2*p)<1e-7
    peak=.5-.25/sin(pi/4)
    assert abs(continuum(pi/4,1.,peak)[1]-2**.5)<1e-11
    result=comparison()
    for key in ['micro','diffuse']:
        assert abs(result[-1][key]-1.5)<.002 and result[-1][key]<2.
    assert abs(result[0]['cantor_atom_sum']-63/64)<1e-12
