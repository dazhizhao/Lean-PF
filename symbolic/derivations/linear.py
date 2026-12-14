"""Dimensional reduction and analytic branch of the associated linear law.

All scalars are real. Material constants E, G, f, b and a are positive.
Active interval: t=x/b, 0<t<pi/2, z=1-d_max in (0,1). Positive traction.
All totalized or broken-state values are explicitly obtained as limits.
"""
import sympy as s
import mpmath as mp

E, G, f, b, a, L = s.symbols("E G f b a L", positive=True)
z, sigma = s.symbols("z sigma", positive=True)
t, d, q, w = s.symbols("t d q w", real=True)


def reduce_branch():
    """Check stationarity, turning point, first integral, and opening.

    The local elastic law is eps = sigma*(1+phi)/E. After eliminating
    displacement at prescribed end traction, stationarity uses the reduced
    potential -sigma**2*phi/(2E) + G/(pi*b) * (alpha + d_t**2).
    """
    alpha = 2*d-d**2
    phi = a*alpha/(1-d)**2
    V = alpha-s.pi*b*sigma**2*phi/(2*E*G)
    y = s.sqrt(s.sin(t)**2+z**2*s.cos(t)**2)
    profile = 1-y
    # V(d_max)=0 from d_t=0 at unloaded front and centre.
    # Cancel the nonzero alpha(1-z) only on the damaged branch.
    stress2 = s.solve(V.subs({d:1-z, sigma**2:s.Symbol('S')}), s.Symbol('S'))[0]
    F = s.sqrt(2*E*G/(s.pi*b*a))
    assert s.simplify(stress2-F**2*z**2) == 0
    reduced = s.factor(V.subs(sigma,F*z))
    assert s.simplify(reduced-alpha*(1-z**2/(1-d)**2)) == 0
    assert s.trigsimp(profile.diff(t)**2-reduced.subs(d,profile)) == 0
    assert s.trigsimp(2*profile.diff(t,2)-reduced.diff(d).subs(d,profile)) == 0
    assert profile.subs(t,0)==1-z and profile.subs(t,s.pi/2)==0
    assert all(profile.diff(t).subs(t,i)==0 for i in (0,s.pi/2))
    assert s.simplify(profile.diff(z) + z*s.cos(t)**2/y) == 0
    # Independent reduction: Y=(1-d)^2 satisfies Y_tt+4Y=2(1+z²)
    # whenever the active ODE and the zero first-integral constant hold.
    Y = (1-d)**2
    assert s.cancel(Y.diff(d,2)*reduced+Y.diff(d)*reduced.diff(d)/2
                    +4*Y-2*(1+z**2)) == 0
    assert s.trigsimp(Y.subs(d,profile)-(1-(1-z**2)*s.cos(t)**2)) == 0
    # q=tan t on [0,pi/2). Verify the Jacobian and rational integrand.
    kernel = phi.subs(d,profile)/a
    assert s.trigsimp(kernel-(1/y**2-1)) == 0
    Q = s.cancel(kernel.subs(t,s.atan(q))*s.diff(s.atan(q),q))
    assert s.cancel(Q-1/(q**2+z**2)+1/(q**2+1)) == 0
    primitive = s.atan(q/z)/z - s.atan(q)
    assert s.cancel(primitive.diff(q)-Q)==0
    I = s.limit(primitive,q,s.oo)-primitive.subs(q,0)
    assert s.simplify(I-s.pi*(1/z-1)/2)==0
    assert s.limit(I,z,0,dir='+')==s.oo
    assert s.limit(z*I,z,0,dir='+')==s.pi/2
    assert s.limit(I,z,1,dir='-')==0
    opening = s.factor(2*b*a*F*z*I/E)
    assert s.simplify(opening-2*G*(1-z)/F)==0
    stress = s.simplify(F*s.solve(opening-w,z)[0])
    wc = s.limit(opening,z,0,dir='+')
    assert s.simplify(stress-F*(1-w/wc))==0
    assert s.integrate(stress,(w,0,wc)).simplify()==G
    a0 = 2*E*G/(s.pi*b*f**2)
    assert F.subs(a,a0)==f
    delta = (2*L*F*z/E + opening).subs(a,a0)
    assert s.simplify(-delta.diff(z)-(2*G/f-2*L*f/E))==0
    assert s.simplify(delta.subs(L,E*G/f**2)-2*G/f)==0
    # For a(b)>0 differentiable, strength constant on a connected interval
    # exactly when (b a)' vanishes. G stays fixed in this comparison.
    A = s.Function('A',positive=True)(b)
    assert s.simplify(2*F.subs(a,A).diff(b)/F.subs(a,A)
                      +(b*A).diff(b)/(b*A))==0
    return dict(strength=F, opening=opening, stress=stress, limit_opening=wc)


def independent_integrals():
    """Cross-check four separate integrals, including the surface energy.

    Geometry and gradient contribute 2G/pi times the half-band integral
    of alpha+d_t**2. Cohesive external work also includes elastic compliance.
    """
    with mp.workdps(85):
        for z0 in map(mp.mpf, ('1e-9','0.01','0.3','0.95','0.99999999')):
            T = mp.pi/2
            y2 = lambda t: mp.sin(t)**2 + z0**2*mp.cos(t)**2
            ts = [0,z0,T]
            direct = mp.quad(lambda t: 1/y2(t)-1,ts)
            rational = mp.quad(lambda q: 1/(q*q+z0**2)-1/(q*q+1),
                               [0,z0,1,mp.inf])
            # 1D first-integral coordinate change d = d_max*(1-u²).
            # Cancel u analytically before sampling the turning point.
            def opening_d(u):
                d = (1-z0)*(1-u**2)
                return 2*mp.sqrt((1-z0)*d*(2-d))/((1-d)*mp.sqrt(1-d+z0))
            by_damage = mp.quad(opening_d,[0,mp.sqrt(z0),1])
            ref = T*(1/z0-1)
            assert max(abs(1-v/ref) for v in (direct, rational, by_damage)) < mp.mpf('1e-55')
            def density(t):
                dt = -(1-z0**2)*mp.sin(t)*mp.cos(t)/mp.sqrt(y2(t))
                return 1-y2(t)+dt**2
            surf = mp.quad(density,ts)/T
            assert abs(surf-(1-z0)) < mp.mpf('1e-55')
            assert abs(surf+z0*(1-z0)-(1-z0**2)) < mp.mpf('1e-55')



def verify_Hessian_and_homogeneous_branch():
    """W18 (2.17), (2.38)-(2.39), and a displacement-controlled bar.

    The uniform branch allows Neumann damage boundaries. It is not
    localized, and does not satisfy the end constraints of W18 §3.1.
    t=x/b has total interval length T, y=1-d, a=a1/2. After eliminating
    displacement the scaled energy is
        integral(1-y²+y_t²) + C/integral(g),
    C=pi*E*Delta²/(2*G*b), g=1/omega.
    """
    y,T,C = s.symbols("y T C",positive=True)
    e = s.Symbol("epsilon",real=True)
    D = a+(1-a)*y**2
    omega = y**2/D
    psi = E*e**2*omega/2
    assert s.cancel(omega.diff(y,2)-2*a*(a-3*(1-a)*y**2)/D**3)==0
    assert s.cancel(s.hessian(psi,(e,y)).det()+3*a*E**2*e**2*y**2/D**3)==0
    g = 1/omega
    a0 = 2*E*G/(s.pi*b*f**2)
    U = T*(1-y**2)+C/(T*g)
    Cstar = T**2*g**2*y**4/a
    assert s.cancel(U.diff(y).subs(C,Cstar))==0
    Delta = T*b*f*y**2*g/E
    assert s.cancel((s.pi*E*Delta**2/(2*G*b)-Cstar).subs(a,a0))==0
    assert s.cancel((Delta-T*b*f*y**2/E).subs(a,a0)
                    -2*G/f*T/s.pi*(1-y**2))==0
    # Fixed C, perturbation eta=m+v, integral v=0.
    # Coefficients of integral v² and T*m² in the half-Hessian,
    # apart from the positive integral of v_t².
    loc = -1-Cstar*g.diff(y,2)/(2*(T*g)**2)
    mean = loc+Cstar*T*g.diff(y)**2/(T*g)**3
    assert s.cancel(loc+4)==0
    assert s.cancel(mean-4*(a-1)*y**2/D)==0
    assert s.cancel(U.diff(y,2).subs(C,Cstar)/(2*T)-mean)==0


def check_profile_rate():
    """Differentiate at fixed x and b and evaluate the spatial factor."""
    y = s.sqrt(1-(1-z**2)*s.cos(t)**2)
    actual = -s.diff(1-y,z)
    comparison = z/y
    assert s.simplify(actual-comparison*s.cos(t)**2)==0
    subs = {t:s.pi/3,z:s.Rational(1,2)}
    assert s.simplify(actual.subs(subs)-1/s.sqrt(52))==0
    assert s.simplify(comparison.subs(subs)-4/s.sqrt(52))==0
    assert actual.subs(t,s.pi/2)==0
    with mp.workdps(80):
        rate=mp.diff(lambda m:1-mp.sqrt(1-m*(2-m)*mp.cos(mp.pi/3)**2),
                     mp.mpf('0.5'))
        assert abs(rate-1/mp.sqrt(52)) < mp.mpf('1e-65')


def check_element_identities():
    """Element compliance, central stress relation and angular cubic moment."""
    H,l,r,R=s.symbols("H l r R",positive=True)
    v=s.Symbol("v",real=True)
    A=2+H**2/3
    c=(2-2*H**2/3)/A
    compliance=s.integrate(1/(l*(1-v)+r*v)**2,(v,0,1))
    # SymPy may split out the constant-element case. Verify both.
    if compliance.is_Piecewise:
        compliance=compliance.args[0].expr
    assert s.cancel(compliance-1/(l*r))==0
    assert s.integrate(l**-2,(v,0,1))==l**-2
    J=(l-r)**2/H+H*(1+R-(l**2+l*r+r**2)/3-R/(l*r))
    assert s.cancel(H*J.diff(l)/A-c*l+r-H**2*R/(A*l**2*r))==0
    # q=tan(t)/z gives J3 = integral of theta'(t)^3 below.
    J3=s.integrate((1+z**2*q**2)**2/(z**2*(1+q**2)**3),(q,0,s.oo))
    assert s.cancel(J3-s.pi*(3+2*z**2+3*z**4)/(16*z**2))==0
    slope=-H**2*J3.diff(z)/(3*s.pi)
    assert s.limit(slope.subs(z,H**s.Rational(2,3)),H,0,dir='+')==s.Rational(1,8)


if __name__ == "__main__":
    print(reduce_branch())
    independent_integrals()
    verify_Hessian_and_homogeneous_branch()
    check_profile_rate()
    check_element_identities()
