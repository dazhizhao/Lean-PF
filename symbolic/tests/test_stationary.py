"""Independent local identities and regression checks for the B/C experiments."""
import json
from pathlib import Path
import numpy as np
from experiments.stationary import Bar, endpoint
from experiments.coupled import Coupled, end_test, path, switch


def archive(name):
    return json.loads((Path(__file__).parents[2]/"experiments"/(name+".json")).read_text())


def test_condensed_endpoint_and_stationary_branch():
    for n in (8,32):
        b=Bar(n)
        z=1e-7
        Y,s,U=b.stationary(z)
        e=endpoint(n)
        assert e["jac_min"]>0
        assert abs(s/z-e["ds_dz"])<1e-5
        assert abs((U-e["W"])/z-e["dU_dz"])<2e-4
        c=(2-2*b.H**2/3)/(2+b.H**2/3)
        r=(2+b.H**2/3)*z*z*Y[1]*(Y[1]-c*z)/b.H**2
        assert abs(s*s/r-1)<1e-12
    for row in archive("stationary")["continuation"]:
        regular,small,large=row["roots"]
        assert regular["U"]==.90 and small["U"]==large["U"]==.95
        assert small["ds_dg"]<0<large["ds_dg"] and small["z"]<large["z"]
        assert small["unilateral_trial"]<0<large["eig_even"]
        for root in row["roots"]:
            assert root["kkt_pristine"]<1e-9
            assert abs(root["ds_dg"]-root["adj"])<1e-9
            assert abs(root["fd"]-root["ds_dg"])<2e-6


def test_coupled_mechanics_and_tangent():
    b=Coupled(8)
    Y,s,U=b.stationary(.215,g=1.03)
    V=b.mechanics(Y,1.03,U)
    E,F,K,a=b.pair(V,Y,1.03,U)
    assert abs(E-b.objective(Y,1.03,U)[0])<1e-10
    assert max(abs(a-s))<1e-10 and max(abs(F))<1e-9
    # Off shell, compare energy, residual and tangent on mixed directions.
    x=np.r_[V,Y]
    d=np.cos(np.arange(len(x)))
    x+=.002*d
    e=1e-22
    E,F,K,_=b.pair(x[:15],x[15:],1.03,U)
    t=x+1j*e*d
    Ec,Fc,_,_=b.pair(t[:15],t[15:],1.03,U)
    np.testing.assert_allclose(Ec.imag/e,F@d,rtol=1e-10)
    np.testing.assert_allclose(Fc.imag/e,K@d,atol=1e-10)
    joint=b.mixed(Y,1.03,U)
    ref=b.diagnose(Y,1.03,U)
    assert abs(joint["ds_dg"]-ref["fd"])<1e-6
    assert abs(joint["adj"]-ref["ds_dg"])<1e-9
    assert joint["schur_error"]<1e-10


def test_history_and_front_release():
    b=Coupled(8)
    j,a=[path(b,mode,loads=[.5,.55,.75,.9,.95]) for mode in ("joint","alternating")]
    for x,y in zip(j["steps"],a["steps"]):
        assert abs(x["stress"]-y["stress"])<1e-6
        for step in (x,y):
            assert step["kkt"]<=1e-9 and step["max_healing"]<=0
            assert step["energy"]<=step["start_energy"]+1e-12
    assert end_test(b,8)["front_grad"]>0>end_test(b,9)["front_grad"]
    left,right=sorted((r for r in switch(b)["probes"] if r["feasible"]),key=lambda t:t["dg"])
    assert left["dg"]<0<right["dg"] and left["k"]>right["k"]
    assert abs(left["ds_dg"]-right["ds_dg"])>1e-4


def test_odd_modes_and_inverse():
    data=archive("coupled")
    for row in data["odd"][:2]:
        assert row["prev_margin"]>0 and row["change"]<0 and row["odd"]<0
        p,m=row["relaxed"][:2]
        assert p["history"] and m["history"]
        for side in (p,m):
            assert side["kkt"]<1e-9 and side["prev_active"]>0
            assert side["eig_min"]>0 and side["min_multiplier"]>0
            assert side["max_healing"]<=0 and side["displacement_error"]<1e-12
        np.testing.assert_allclose(p["profile"],m["profile"][::-1],atol=1e-7)
        assert np.max(abs(np.subtract(p["profile"],m["profile"])))>1e-3
    inv=data["inverse"][0]
    assert inv["N"]==32 and inv["grad"]>0>inv["true_grad"]
    assert inv["J1"]<inv["J"] and inv["true_J1"]>inv["true_J"]
    assert inv["estimate"]<1<inv["true_g"]
    assert all(row["grad"]<0 for row in data["inverse"][1:])


def test_traction_continuation():
    for cls in (Bar,Coupled):
        b=cls(32)
        r=b.moving(b.H**(2/3))
        Y,s,U=b.stationary(r["z"])
        assert abs(s-r["s"])+abs(U-r["U"])<1e-10
        assert abs(b.diagnose(Y,1.,U)["ds_dg"]-r["ds_dg"])<1e-8


def test_inner_layer_geometric_bounds():
    """Check the rational identities used for the C low-opening exclusion.
    This is algebraic verification only. Compactness and limiting estimates
    are analytic arguments, not outputs of this test.
    """
    import sympy as sp
    R=sp.Rational
    l,r,t,z,d,q,u=sp.symbols("l r t z d q u",positive=True)
    def identity(a,b):
        assert sp.cancel(a-b)==0

    # m_z, its first derivative, and the mass matrix in the inner limit.
    w=l*(1-t)+r*t
    f=w**2/(1-R(3,4)*z*z*w*w)
    identity(sp.diff(f,l),2*(1-t)*w/(1-R(3,4)*z*z*w*w)**2)
    m=(l*l+l*r+r*r)/3
    identity(sp.integrate(f.subs(z,0),(t,0,1)),m)
    identity(sp.diff(m,l),(2*l+r)/3)
    identity(m-l*r,(r-l)**2/3)
    p0=r-l-(2*l+r)*d*d/6
    p1=r-l+(l+2*r)*d*d/6
    identity(p1**2-p0**2,(r*r-l*l)*(d*d+d**4/12))

    # The tangent comparison after positive denominators are cleared.
    M=m.subs({l:1,r:q})
    A=p0.subs({l:1,r:q})
    B=q*p1.subs({l:1,r:q})
    C=M*d
    identity(B-A,(q-1)**2+M*d*d)
    gap=sp.expand((C*C+A*B)*(1+d*d/3)-q*(B-A))
    c2,c4,c6=(gap.coeff(d,k) for k in (2,4,6))
    identity(gap,d*d*c2+d**4*c4+d**6*c6)
    identity(c2,(q-1)**2*(M/3+q/2))
    identity(c6,-q*(q+2)*(2*q+1)/108)
    identity(108*(c4+c6*6*(q-1)/(q+2)),
             4*(q-1)**4+12*(q-1)**3+3*(q-1)**2+9)

    # First-cell formula. For d<pi/2, d^2<5/2 and 1<=sqrt(q)<2.
    first=(6+2*d*d)/(6-d*d)
    identity(A.subs(q,first),0)
    tan_phi=d*(d*d+3)*(d*d+12)/(d**4+6*d*d+36)
    identity((B/C).subs(q,first),tan_phi)
    identity(3*u**3-3*M.subs(q,u**2),(u-1)*(u*u*(2-u)+u+1))
    x=R(5,2)
    assert (6+2*x)/(6-x)<4 and 1+x/12<R(11,10)**2
    poly=2376+36*d*d-189*d**4-27*d**6-d**8
    den=d**10+31*d**8+309*d**6+1188*d**4+1728*d*d+1296
    identity(sp.diff(d-sp.atan(tan_phi)-d**3/12,d),d**4*poly/(4*den))
    assert 2376>189*x*x+27*x**3+x**4
    # Sum of the tail deficits via Cauchy-Schwarz, with the maximum step P.
    identity(sp.integrate(t**(-4),(t,r,sp.oo)),1/(3*r**3))
    identity(d**3/12-R(11,90)*d*d+R(10648,273375),
             (d-R(44,45))**2*(d+R(22,45))/12)
