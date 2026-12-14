"""Independent exact checks of moment cancellation, higher jets and truncation."""
import sympy as sy


def identities():
    q,z,H,c,C = sy.symbols('q z H c C',positive=True)
    # q=tan(t)/z; P(t)=d(theta)/dt. Integrate P^3 dt on the full half-band.
    J=sy.integrate((1+z*z*q*q)**2/(z*z*(1+q*q)**3),(q,0,sy.oo))
    assert sy.simplify(J-sy.pi*(3+2*z**2+3*z**4)/(16*z**2))==0
    leading=sy.factor(H**2*(sy.Rational(1,6)-J/(3*sy.pi)))
    assert sy.simplify(leading+H**2*(1/z-z)**2/16)==0
    for k in range(7):
        assert sy.limit(sy.diff(leading,z,k)*z**(2+k)/H**2,z,0,dir='+')==(
            (-1)**(k+1)*sy.factorial(k+1)/16)
    mom=7*c/32+2*(2*c*c-1)*C/16+(4*c**3-3*c)*(4*C*C-1)/96
    assert sy.expand(mom.subs(C,1)+sy.Rational(1,8)-c*(1+c)**2/8)==0
    x,h,U,l,g=sy.symbols('x h U l g')
    s=lambda t:(t-U)/(t-l)
    assert sy.simplify((s(g+h)-s(g-h))/(2*h)-sy.diff(s(g),g)-
                       (U-l)*h*h/((g-l)**2*((g-l)**2-h*h)))==0
    W=sy.Function('W')
    r=(U-l*x)/W(x)
    assert sy.simplify(sy.diff(r,x).subs(U,l*x+g*W(x))+(l+g*W(x).diff(x))/W(x))==0
    return leading


if __name__ == "__main__":
    print(identities())
