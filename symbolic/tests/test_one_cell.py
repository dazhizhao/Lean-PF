"""Fixed half-band meshes, prescribed continuum traction and exact P1 compliance."""
import mpmath as mp
import sympy as sp


def test_exact_element_integral():
    t = sp.Symbol("t", real=True)
    z = sp.Symbol("z", positive=True)
    # Keep the interpolated integrity affine, not the compliance.
    W = z * sp.integrate(((1-t)*z + t)**(-2) - 1, (t, 0, 1), conds="none")
    assert sp.cancel(W - (1-z)) == 0
    assert sp.cancel(sp.diff(W, z) + 1) == 0
    assert sp.cancel(sp.diff(W, z, 2)) == 0
    for r in (sp.Rational(1, 1000), sp.Rational(1, 5), sp.Rational(1, 2), sp.Rational(9, 10)):
        assert W.subs(z, r) == 1-r


def test_fixed_grid_quadrature_and_limit():
    # High precision integration of the actual interpolant, independent of
    # the closed cell formula. Extra quadrature breaks resolve the endpoint.
    with mp.workdps(60):
        for n in (1, 2, 4, 8):
            h = mp.pi/(2*n)
            limit = 1/(n*mp.sin(h))
            assert limit == 1 if n == 1 else limit < 1
            for r in ("0.9", "0.5", "0.125", "0.0000000001"):
                z = mp.mpf(r)
                y = [mp.sqrt(mp.sin(i*h)**2+z*z*mp.cos(i*h)**2) for i in range(n+1)]
                total = mp.mpf(0)
                for i, (left, right) in enumerate(zip(y, y[1:])):
                    cuts = [0, 1]
                    if i == 0 and z < mp.mpf(".001"):
                        cuts = [0, z, mp.sqrt(z), 1]
                    total += mp.quad(lambda t: ((1-t)*left+t*right)**-2 - 1, cuts)
                observed = z*total/n
                closed = z*sum(1/(a*b)-1 for a,b in zip(y, y[1:]))/n
                assert abs(observed-closed) < mp.mpf("1e-45")
                if n == 1:
                    assert abs(observed-(1-z)) < mp.mpf("1e-45")
                if r == "0.0000000001":
                    assert abs(observed-limit) < mp.mpf("2e-9")
                    if n > 1:
                        assert observed < 1-z
