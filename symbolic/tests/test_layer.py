"""Phase 2. Exercise new experiments without writing to the archived observations."""
from pathlib import Path
from math import pi, factorial
import json
import numpy as np
import mpmath as mp
from experiments.layer import sample, branch, fold, enriched, inverse
from experiments.variants import extended,inner,estimate,regularized
from experiments.stationary import Bar
from experiments.coupled import Coupled
from symbolic.derivations.layer import identities


def archive(name):
    return json.loads((Path(__file__).parents[2]/'experiments'/(name+'.json')).read_text())


def test_asymptotic_constants_and_taylor_jets():
    identities()
    with mp.workdps(65):
        for n,x in ((7,'0.007'),(9,'0.22'),(12,'0.97')):
            z=mp.mpf(x)
            def w(a):
                y=[mp.hypot(mp.sinpi(mp.mpf(j)/(2*n)),a*mp.cospi(mp.mpf(j)/(2*n)))
                   for j in range(n+1)]
                return a*mp.fsum(1/(l*r)-1 for l,r in zip(y,y[1:]))/n
            ref=[float(mp.diff(w,z,i)) for i in range(5)]
            np.testing.assert_allclose(sample(n,float(z),4),ref,rtol=2e-8,atol=5e-12)
    for r in archive("layer")["paths"]:
        if r["N"]==65536 and r["q"]<=2/3:
            np.testing.assert_allclose(r["scaled"],[(-1)**(j+1)*factorial(j+1)/16
                                                     for j in range(5)],rtol=.002)


def test_finite_bounds_and_enriched():
    for n in (1,2,13,128,2048):
        for z in (.00001,.02,.1,.5,.99,1.):
            w,d=sample(n,z)
            R=(np.sin(pi/(2*n))/z)**2
            assert abs(z*(d+1)-R*(w+z)/8)<=R*(w+z)*(2*z*z+3*R)+1e-10
            if n*z>=1:
                assert abs(w-(1-z)+(1-z*z)*R/16)<=R*(4*z+3*R+.5/(n*z))+1e-12
            np.testing.assert_allclose(enriched(n,z),[1-z,1-z,-1],atol=4e-10)
            np.testing.assert_allclose(extended(n,z),[w,d],atol=3e-10)


def test_fixed_moving_derivatives_and_ad_archive():
    data=archive("layer")
    for row in (data["fixed"][0],data["fixed"][-1],data["moving"][-2]):
        check=branch(row["N"],row["lam"],row["U"])
        x,y=check['roots']
        assert x['dg']<0<check['continuum_dg']<y['dg']
        for a,b in zip(check['roots'],row["roots"]):
            assert abs(a['dg']-a['fd'])<5e-6
            assert abs(a['z']-b['z'])<1e-10 and a['residual']<1e-11
    ad=archive("ad")
    assert ad['x64'] and len(ad['rows'])==6
    for a in ad['rows']:
        n=a["N"]
        w,d=sample(n,a['z'])
        l=.95 if n==16384 else .5
        assert abs(l*a['z']+w-a['load'])<1e-11
        assert abs(d-a["Wz_AD"])<2e-10
        for name in ("dg_forward","dg_reverse","dg_adjoint"):
            assert abs(a[name]+w/(l+d))<2e-7


def test_fold_inverse_and_inner_layer():
    for l in (.5,.95):
        n=16384
        z=fold(n,l,1)
        w,d,dd=sample(n,z,2)
        assert abs(l+d)<1e-10 and dd<0
        assert abs(z/(pi/(2*n))**(2/3)*(8*(1-l))**(1/3)-1)<.002
    left,right=inverse()
    assert left["grad"]>0>right["grad"]
    assert left['g_fit']<1<right['g_fit'] and right['J_fit']<1e-12
    u=archive('variants')
    assert abs(inner(u["inner_root"])-.9)<1e-11
    assert abs(sample(32768,u["scaled_index"]/32768)[0] + u['scaled_index']/32768-.9)<2e-9


def test_re_equilibrated_certificates():
    for family in Bar,Coupled:
        row=estimate(family,32,.9,.025)
        assert row['error']<=row['bound']
    assert all(r['error']<=r['bound'] for r in archive('variants')['certificates'])
    k=.0001
    for z in (.005,.1,.9):
        h=1e-7
        fd=(regularized(z+h,k)[0]-regularized(z-h,k)[0])/(2*h)
        assert abs(regularized(z,k)[1]-fd)<1e-7


def test_power_graded_prediction_and_higher_counterexample():
    from math import gamma as gamma_fn
    for r in archive("variants")["graded"][-3:]:
        a=r["gamma"]
        # integral v^(2-2/a)/(1+v²)^3 dv = Beta(b,3-b)/2
        b=(3-2/a)/2
        moment=gamma_fn(b)*gamma_fn(3-b)/4
        T=pi/2
        coeff=a*a*T**(2/a)*moment/(6*T)
        assert abs(r["slope_error"]-2*coeff/a)<.001
    for n in (128,512):
        assert sample(n,.01/n,3)[3]<0<sample(n,(pi/(2*n))**.5,3)[3]
    check=branch(128,.5,.95)
    np.testing.assert_allclose([r["z"] for r in check["roots"]],[.013979138,.098084995],atol=1e-9)
