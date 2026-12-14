"""Level A (sampling) and C (mixed fixed front equilibrium)."""
import json
from math import pi, factorial
from .data import WORK as DATA
import mpmath as mp
import numpy as np
from experiments import coupled, layer



def defect(t):
    """t - sin(t), 0 <= t <= pi/2. First omitted term <= t^27/27!."""
    a = 0.
    for i in range(12, 0, -1):
        a = (-1)**(i+1)/factorial(2*i+1) + t*t*a
    return t**3*a


def errors(n, z):
    if n == 1:
        return 0., 0.
    h = pi/(2*n)
    s, c = layer.grid(n)
    y2 = s*s+(z*c)**2
    dot = s[:-1]*s[1:]+z*z*c[:-1]*c[1:]
    det = z*np.sin(h)
    angle = np.arctan2(det, dot)
    # Sum of angles = n*h. Remove the two linear terms algebraically.
    value = (defect(h)-np.mean(defect(angle)))/np.sin(h)
    # Rationalize the cosine difference, then expand
    # y²[i+1]-y²[i-1] = (1-z²) sin(2t_i) sin(2h), avoiding cancellation.
    C = dot/np.sqrt(y2[:-1]*y2[1:])
    sc = s[1:-1]*c[1:-1]
    diff = det**2*(1-z*z)*2*sc*np.sin(2*h)/(
        y2[:-2]*y2[1:-1]*y2[2:]*(C[1:]+C[:-1]))
    slope = np.sum(sc/y2[1:-1]*diff)/(n*np.sin(h))
    return value, slope


def check_mp(n, z):
    # Independent complex step of the original cell sum, without angular identities.
    a, b = errors(n, z)
    with mp.workdps(75):
        x, eps = mp.mpf(float(z)), mp.mpf("1e-30")
        v = mp.mpc(x, eps)
        y = [mp.sqrt(mp.sinpi(mp.mpf(i)/(2*n))**2+
                     (v*mp.cospi(mp.mpf(i)/(2*n)))**2) for i in range(n+1)]
        err = v*mp.fsum(1/(l*r)-1 for l, r in zip(y, y[1:]))/n-(1-v)
        e, de = err.real, err.imag/eps
        return dict(N=n, z=z, value_mp=mp.nstr(e, 35), slope_mp=mp.nstr(de, 35),
                    delta_value=float(abs(a-e)), delta_slope=float(abs(b-de)))


def mixed(n):
    bar = coupled.Coupled(n)
    root = next(r for r in bar.scan()["roots"] if r["U"] == .95)
    y = bar.stationary(root["z"])[0]
    result = coupled.inverse(bar, y, .95)
    result.update(base=bar.mixed(y, 1., .95), equilibrium=root)
    for key, g in [("after", result["g1"]), ("fit", result["estimate"])]:
        result[key] = bar.mixed(bar.root_at_load(y, g, .95), g, .95)
    return result


def compute():
    n = 2**np.arange(1, 17)
    h = pi/(2*n[:, None])
    z = np.geomspace(1e-6, .8, 101)
    e, de = np.array([[errors(i, x) for x in z] for i in n]).transpose(2, 0, 1)
    np.savez_compressed(DATA/"E03.npz", N=n, H=h.ravel(), z=z, W=1-z+e, Wz=de-1,
                        sign=np.sign(de-1), abs0=abs(e), abs1=abs(de),
                        rel0=abs(e)/(1-z), rel1=abs(de), leading0=-h*h/(16*z*z),
                        leading1=h*h/(8*z**3), scaled0=e*z**2/h**2, scaled1=de*z**3/h**2)
    paths, material = [], []
    for j in n[4:].tolist():
        H = pi/(2*j)
        for r in (.5, 2/3, .8):
            x = H**r
            a, b = errors(j, x)
            paths.append(dict(N=j, H=H, r=r, z=x, W=1-x+a, Wz=b-1, e0=abs(a),
                              e1=abs(b), c0=a*(x/H)**2, c1=b*x**3/H**2))
            if r == 2/3:
                material.append(layer.branch(j, .95, 1-.05*x+a))
    checks = [check_mp(i, x) for i, x in
              [(1, 1e-6), (1, .8), (2, 1e-6), (32, .8), (512, 1e-6),
               (512, pi/1024), (2048, (pi/4096)**(2/3)), (8192, .8), (65536, .8)]]
    result = dict(one_cell=dict(z=z.tolist(), W=(1-z).tolist(), Wz=-1, e0=0, e1=0),
                  mp=checks, paths=paths, fixed_U=material, model_C=[mixed(j) for j in (32, 64, 128)])
    (DATA/"E03.json").write_text(json.dumps(result, indent=2, allow_nan=False)+"\n")
