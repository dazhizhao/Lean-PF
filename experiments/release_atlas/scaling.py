"""Exact active band and single jump energies in normalized material units."""
from .data import WORK as DATA
import numpy as np


def compute():
    b = np.array([.1, .2, .4, .6])
    m = np.array([.2, .6, .9])
    x = np.linspace(-1., 1., 2001)
    astar = 2/np.pi
    a0 = np.array([astar/b, np.full_like(b, astar/.2)])
    F = np.sqrt(astar/(b*a0))
    t = np.minimum(np.abs(x)/b[:, None, None], np.pi/2)
    d = 1-np.hypot(np.sin(t), (1-m[:, None])*np.cos(t))
    phase = np.linspace(0., 1., 501)
    w = 2*phase/F[..., None]
    traction = F[..., None]*(1-phase)
    n = np.arange(1, 17)
    bn = 2.**(-n)
    ratio = np.array([np.sqrt(bn), np.ones_like(bn), 1/np.sqrt(bn),
                      1+.5*(-1)**n*np.sqrt(bn), 1+.5*(-1)**n])
    peak = 1/np.sqrt(ratio)
    opening = np.unique(np.r_[np.linspace(0., 3., 601), np.geomspace(.001, 32, 401)])
    q = np.minimum(peak[..., None]*opening/2, 1.)
    energy = q*(2-q)
    np.savez_compressed(DATA/"E01.npz", b=b, m=m, x=x, damage=d,
                        a0=a0, peak=F, wc=2/F, phase=phase, w=w, traction=traction,
                        w_m=2*m/F[..., None], traction_m=F[..., None]*(1-m),
                        area=np.trapezoid(traction, w, axis=-1), n=n, bn=bn,
                        ratio=ratio, A=astar*ratio, path_peak=peak, opening=opening,
                        surface=energy, surface_w1=energy[..., np.searchsorted(opening, 1.)])
