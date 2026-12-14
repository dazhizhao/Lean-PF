"""Real-valued toolchain examples only."""
import sympy as s
import mpmath as mp

a, b, d, e, q = s.symbols("a b d epsilon q", real=True)
E, G, f, length, A, z = s.symbols("E G f length A z", positive=True)
alpha = 2*d - d**2


def test_square():
    assert s.expand((a+b)**2) == a**2+2*a*b+b**2


def test_energy():
    W = E*e**2/2
    assert (W.diff(e), W.diff(e, 2)) == (E*e, E)


def test_geometry():
    assert [alpha.subs(d, i) for i in (0, 1)] == [0, 1]
    assert alpha.diff(d) == 2*(1-d) and alpha.diff(d, 2) == -2
    assert s.calculus.util.function_range(alpha, d, s.Interval(0, 1)) == s.Interval(0, 1)


def test_integral():
    assert s.simplify(4*s.integrate(s.sqrt(alpha), (d, 0, 1))) == s.pi
    with mp.workdps(70):
        assert abs(4*mp.quad(lambda x: mp.sqrt(x*(2-x)), [0, 1])-mp.pi) < mp.mpf('1e-60')


def test_degradation():
    t = 1-d
    D = t**2 + A*alpha
    w = t**2/D
    assert [w.subs(d, i) for i in (0, 1)] == [1, 0]
    assert s.expand(D-A-(1-A)*t**2) == 0
    assert s.cancel(w.diff(d)+2*A*t/D**2) == 0
    assert s.cancel(w.diff(d, 2)-2*A*(A-3*(1-A)*t**2)/D**3) == 0
    assert [s.limit(w.diff(d, i), d, 1, dir='-') for i in range(3)] == [0, 0, 2/A]
    # Interior parameterization d = r/(1+r), r > 0.
    r = s.Symbol("r", positive=True)
    assert s.factor(D.subs(d, r/(1+r))).is_positive
    assert s.factor(w.diff(d).subs(d, r/(1+r))).is_negative


def test_elimination():
    def substitute(x):
        a0 = 2*E*G/(s.pi*length*x**2)
        return s.sqrt(2*E*G/(s.pi*length*a0))
    assert substitute(f) == f
    g = s.Symbol('g', real=True, nonzero=True)
    assert substitute(g) == s.Abs(g)


def integral():
    return s.integrate(1/(q**2+z**2)-1/(q**2+1), (q, 0, s.oo))


def test_improper():
    assert s.simplify(integral()-s.pi/2*(1/z-1)) == 0
    with mp.workdps(70):
        v = mp.mpf('0.3125')
        val = mp.quad(lambda x: 1/(x*x+v*v)-1/(x*x+1), [0, 1, mp.inf])
        assert abs(val-mp.pi/2*(1/v-1)) < mp.mpf('1e-60')


def test_limits():
    I = integral()
    assert s.limit(z*I,z,0,dir='+') == s.pi/2
    assert s.limit(I,z,1,dir='-') == I.subs(z,1) == 0
    assert I.subs(z,0).has(s.zoo)
    assert s.limit(I,z,0,dir='+') == s.oo


def test_compliance():
    r = s.Symbol("rho", positive=True)
    K = s.Matrix([[2+r,-1],[-1,1+r]])
    assert K[0,0].is_positive and K.det().expand().is_positive
    F = s.Matrix([a,b])
    u = K.inv()*F
    C = F.dot(u)
    assert s.cancel(C.diff(r) + u.dot(K.diff(r)*u)) == 0


def test_variation():
    x = s.Symbol('x',real=True)
    u = s.Function('u')(x)
    L = E*u.diff(x)**2/2 - a*u
    eq, = s.euler_equations(L,u,x)
    assert s.expand(eq.lhs-eq.rhs+E*u.diff(x,2)+a) == 0
