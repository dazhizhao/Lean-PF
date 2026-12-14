"""Power-law inverse law. p < 1 is a geometric extrapolation only."""
from .data import WORK as DATA
import numpy as np
from scipy.interpolate import CubicSpline

NODES, WEIGHTS = np.polynomial.legendre.leggauss(8)


def reconstruct(p, m, x, cells=2048):
    z = 1-m
    h = np.pi/(2*cells)
    t = h*np.arange(cells+1)
    a = t[:-1, None]+h*(1+NODES)/2
    # log u with u=z²/y². Quadrature never evaluates either singular endpoint.
    logu = -np.log1p((1-z*z)*(np.sin(a)/z)**2)
    kernel = np.sqrt(np.expm1(logu)/np.expm1(p*logu))
    X = np.r_[0., np.cumsum(h/2*(kernel@WEIGHTS))]
    width = X[-1]
    angle = CubicSpline(X, t)(np.minimum(abs(x), width))
    v = (1-z*z)*np.cos(angle)**2
    return width, np.where(abs(x) < width, v/(1+np.sqrt(1-v)), 0.)


def compute():
    x = np.arange(-900, 901)/400
    m = np.arange(2, 99)/100
    power = [.5, .75, 1., 1.5, 2.]
    width = np.empty((len(power), len(m)))
    field = np.empty((*width.shape, len(x)))
    for i, p in enumerate(power):
        for j, state in enumerate(m):
            width[i, j], field[i, j] = reconstruct(p, state, x)
    inc = np.diff(field, axis=1)
    healing = inc < -1e-12
    # Half profile. Index pairs are inclusive, mirrored about x=0. -1 means empty.
    bounds = np.full((*inc.shape[:2], 2), -1)
    for ij in np.ndindex(*inc.shape[:2]):
        ids = np.flatnonzero(healing[ij] & (x >= 0))
        if ids.size:
            assert (np.diff(ids) == 1).all()
            bounds[ij] = ids[[0, -1]]
    np.savez_compressed(DATA/"E02.npz", x_b=x, p=power, m=m,
                        width=width, damage=field, increment=inc, healing=healing,
                        right_bounds=bounds, healing_max=np.maximum(0., -inc.min(axis=-1)),
                        healing_index=inc.argmin(axis=-1))
