"""Regression checks independent of the Lean proofs."""
import numpy as np
from symbolic.derivations import linear
from experiments import endpoint as ep


def test_crack_branch():
    linear.reduce_branch()


def test_integral_representations():
    linear.independent_integrals()


def test_constitutive_and_variational_convexity():
    linear.verify_Hessian_and_homogeneous_branch()


def test_comparison_rate():
    linear.check_profile_rate()


def test_element_calculus():
    linear.check_element_identities()


def test_angular_interpolation_identity():
    for N in (1,8,32,128):
        H=ep.coefficients(N)[0]
        for z in (1e-8,.1,.7):
            t=np.linspace(0,np.pi/2,N+1)
            angle=np.arctan2(np.sin(t),z*np.cos(t))
            W=ep.interpolate(N,z)
            assert abs(W+z-np.sin(np.diff(angle)).sum()/(N*np.sin(H)))<2e-14
            assert 1/(N*np.sin(H))-1e-13 <= W+z <= 1+1e-13


def test_endpoint_stress_and_stationarity():
    z=1e-7
    for N in (4,8,16,32):
        limits=ep.endpoint(N)
        out=ep.stationary(N,z)
        assert out['residual_inf'] < 1e-9
        for name,W in [('interp',ep.interpolate(N,z)),('stationary',out['W'])]:
            slope=(W-limits[name+'_W'])/z
            assert abs(slope-limits[name+'_slope']) < 2e-4


def test_moving_sensitivity():
    N=16384
    z=ep.coefficients(N)[0]**(2/3)
    assert abs(ep.interpolate(N,z)-(1-z)) < 2e-4
    assert abs(ep.two_sided_slope(ep.interpolate,N,z)+1-.125)<1e-4
