"""Checks of the comparison families and literature readings, not model inputs."""
import mpmath as mp
import sympy as s


def test_w24_endpoint():
    y,A = s.symbols("y A",positive=True)
    mu = A*(1-y*y)/y**2
    w = 1/(1+mu)
    rate = -mu.diff(y)
    assert s.limit(rate / w**2, y, 0, dir='+') == s.oo
    assert s.limit(rate*w**2 / y, y, 0, dir='+') == 2/A
    assert s.simplify(rate*w**2-w.diff(y)) == 0
    with mp.workdps(70):
        for n in (2,8,23):
            t = mp.mpf(10)**(-n)
            om = t*t/(2-t*t)
            assert abs((4/t**3)*om**2/t-1) < 2*t*t


def test_nonassociated():
    z,c,t = s.symbols("z c t",real=True)
    r = (1-z**2)*s.cos(t)**2
    extra = 2*z/s.pi*s.integrate(c*r*(2*r-1),(t,0,s.pi/2))
    W = 1-z+extra
    assert s.simplify(extra-c*z*(1-z**2)*(1-3*z**2)/4) == 0
    assert s.integrate(-2*z*W.diff(z),(z,0,1)) == 1
    assert extra.subs({z:s.Rational(1,2),c:s.Rational(1,2)}) == s.Rational(3,256)
    with mp.workdps(70):
        for x in map(mp.mpf, ('0.1','0.5','0.99')):
            def crack(t):
                u=(1-x**2)*mp.cos(t)**2
                return u/(1-u)+u*(2*u-1)/2
            assert abs(2*x/mp.pi*mp.quad(crack,[0,x,mp.pi/2])
                       -(1-x+x*(1-x*x)*(1-3*x*x)/8)) < mp.mpf('1e-60')


def test_power_threshold():
    with mp.workdps(55):
        for p in map(mp.mpf, ('0.7','1','1.5','3')):
            widths=[]
            for z in map(mp.mpf, ('0.2','0.5','0.9')):
                def integrand(t):
                    u=z*z/(z*z+(1-z*z)*mp.sin(t)**2)
                    if u==1: return 1/mp.sqrt(p)
                    return mp.sqrt((1-u)/(-mp.expm1(p*mp.log(u))))
                widths.append(mp.quad(integrand,[0,mp.pi/2]))
            if p==1:
                assert all(abs(w-mp.pi/2)<mp.mpf('1e-47') for w in widths)
            else:
                assert all((p-1)*(a-b)>0 for a,b in zip(widths,widths[1:]))


def test_w18_bar_and_endpoint_only():
    E,G,f,L = 30000,s.Rational(8,1000),3,100
    assert 2*G/f-2*s.Rational(L*f,E) == -s.Rational(11,750)
    # Outside the power family: D0 = Du does not imply constant D.
    with mp.workdps(50):
        for z in map(mp.mpf, ('0.01','0.5','0.99')):
            def ratio(t):
                y = mp.sqrt(z*z+(1-z*z)*mp.sin(t)**2)
                # Divided difference of r(y)=y²(1+(1-y)²), evaluated without cancellation.
                q = 2-2*(y*y+y*z+z*z)/(y+z)+y*y+z*z
                return mp.sqrt((1+(1-y)**2)/q)
            assert mp.quad(ratio,[0,mp.pi/2]) > mp.pi/2
