"""Resolution and endpoint limits on a symmetric half-band, t=x/b.

W = w/wc, r = (sigma/ft)^2, z = 1-d_max, y = 1-d. Hold the front
fixed at pi/2. Two distinct calculations:
  * P1 interpolation of the exact y at a uniform grid, prescribed sigma;
  * P1 Galerkin stationary damage, displacement eliminated analytically,
    y_N=1 (Dirichlet), symmetry-natural at the centre. Specify y_0=z,
    solve for r from stationarity at the centre. All element energies
    integrated exactly. No irreversibility solver or stability selection.
Run from project root: .venv/bin/python -m experiments.endpoint
"""
from pathlib import Path
import json
import numpy as np
from scipy.optimize import root
from numpy.polynomial.legendre import leggauss


def opening(y, stress, order=None):
    """Exact or Gauss-Legendre integration of a P1 field, normalized."""
    if order is None:
        return stress * np.mean(1/(y[:-1]*y[1:])-1)
    xi, w = leggauss(order)
    values = y[:-1,None]*(1-xi)/2 + y[1:,None]*(1+xi)/2
    return stress * np.mean((values**-2-1) @ (w/2))


def interpolate(N, z, order=None):
    t = np.linspace(0, np.pi/2, N+1)
    y = np.sqrt(np.sin(t)**2+z**2*np.cos(t)**2)
    return opening(y,z,order)


def coefficients(N):
    H = np.pi/(2*N)
    A = 2+H**2/3
    c = (2-2*H**2/3)/A
    return H, A, c


def endpoint(N):
    """One-sided limits and slopes from analytic formulae at fixed N."""
    H, A, c = coefficients(N)
    theta = np.arccos(c)
    y1 = np.sin(theta)/np.sin(N*theta)
    return dict(N=N, H=H, interp_W=1/(N*np.sin(H)),
                interp_slope=np.cos(H)/(N*np.sin(H)**2)-1,
                stationary_W=np.sqrt(A)/(N*H),
                stationary_slope=np.sqrt(A)*y1/H * (
                    (c/2-np.sin(theta)/np.tan(N*theta))/(N*y1**2)-1))


def stationary(N, z, tol=1e-12):
    """Solve the scaled weak equations. Central unknown is z, not traction.

    Scaled by H/A, the centre residual is
      c*y0 - y1 + r*H²/(A*y0²*y1).
    Eliminate r symbolically before taking the endpoint limit.
    """
    H, A, c = coefficients(N)

    def residual(inner):
        y = np.r_[z,inner,1.]
        R = z*z*y[1]*(y[1]-c*z)    # r*H²/A
        return (2*c*inner-y[:-2]-y[2:]
                +R/inner**2*(1/y[:-2]+1/y[2:]))

    t = H*np.arange(1,N)
    init = np.sqrt(np.sin(t)**2+z*z*np.cos(t)**2)
    sol = root(residual,init,tol=tol)
    if not sol.success:
        raise ArithmeticError(sol.message)
    y = np.r_[z,sol.x,1.]
    stress = z*np.sqrt(A*y[1]*(y[1]-c*z))/H
    if not (np.all(np.diff(y)>0) and 0<stress<1):
        raise ArithmeticError("Outside the monotone tensile branch")
    # Independent variation of J = sum [dy²/H + H*(1+r-(l²+lr+rgt²)/3
    #                                  - stress²/(l*rgt))].
    left,right = y[:-1],y[1:]
    def grad(u,v):
        return 2*(u-v)/H + H*(-(2*u+v)/3 + stress**2/(u*u*v))
    g = grad(left,right)
    g[1:] += grad(right,left)[:-1]
    return dict(N=N,z=z,tol=tol,stress=stress,W=opening(y,stress),
                residual_inf=np.max(abs(g)))


def two_sided_slope(func,N,z):
    step = min(1e-6,z/100)
    return (func(N,z+step)-func(N,z-step))/(2*step)


def results():
    grids = [4,8,16,32,64,128]
    nodes = [0.3,0.01,1e-8]
    interp = [dict(N=n,z=z,exact=1-z,W=interpolate(n,z),
                   gauss2=interpolate(n,z,2),gauss8=interpolate(n,z,8))
              for n in grids for z in nodes]
    p1 = [stationary(n,z,tol) for n in grids for z in nodes
          for tol in (1e-8,1e-12)]
    # z=H^(2/3) tends to zero more slowly than the element width.
    # The value and sensitivity are compared at the same moving state.
    sequence = []
    for n in [16,64,256,1024,4096,16384]:
        H,_,_ = coefficients(n)
        z = H**(2/3)
        sequence.append(dict(N=n,z=z,error=interpolate(n,z)-(1-z),
                             slope_error=two_sided_slope(interpolate,n,z)+1))
    return dict(model="exact displacement elimination; fixed half-band; dimensionless",
                endpoint=[endpoint(n) for n in grids],interpolation=interp,
                stationary=p1,sensitivity=sequence)


if __name__ == "__main__":
    data = results()
    Path(__file__).with_suffix('.json').write_text(
        json.dumps(data,indent=2,allow_nan=False)+'\n')
    for n in ('endpoint','sensitivity'):
        print(n, *data[n],sep='\n')
    print("max residual",max(row["residual_inf"] for row in data["stationary"]))
