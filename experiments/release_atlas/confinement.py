"""Window of total width T. Limit s is opening, finite k uses end gap."""
import json
from .data import WORK as DATA
import numpy as np
from numpy import pi
from experiments import confinement as base



def response(r, s):
    if r >= 1:
        return 2*s-s*s, 1-s, pi
    return base.continuum(pi*r, 1., s)


def profile(x, r, s):
    t = min(1., r)*pi/2
    beta = response(r, s)[2]
    m = 1-s if r >= 1 else np.cos(beta/2)/np.cos(t)
    c = np.sin(beta/2)/np.sin(t)
    return np.where(abs(x) < t, 1-np.hypot(m*np.cos(x), c*np.sin(x)), 0.)


def minima():
    rows, failures = [], []
    for r in (.4, .49, .5, .51, .6):
        samples = [.005, .03, .5, .85]
        if r < .5:
            samples.extend((.5-r/np.sin(pi*r))*np.array([.9, 1., 1.1]))
        for s in samples:
            for n in (32, 64, 128):
                row = base.solve(n, r*pi, 1., s)
                if row.get("retry"):
                    failures.append(dict(r=r, N=n, s=s, message=row["reason"]))
                u, v = row["starts"]
                rows.append(dict(**row, r=r, traction_error=row["p1_traction"]-row["traction"],
                                 start_gap=abs(u[0]-v[0]), start_dp=abs(u[1]-v[1])))
    finite_rows = [base.solve(n, r*pi, .95, s) for r in (.25,.5,.75)
           for s in (.15,.5,.85) for n in (16,32,64,128)]
    finite = [dict(T=a["T"], N=a["N"], k=a["k"], end_gap=a["s"],
                   energy=a["energy"], p1=a["p1"], traction=a["traction"],
                   p1_traction=a["p1_traction"]) for a in finite_rows]
    return dict(limit=rows, failures=failures, finite=finite)


def compute():
    r = np.arange(30, 301)/300
    T = pi*r
    s = np.linspace(0., 1., 501)
    e, p, beta = np.array([[response(t, a) for a in s] for t in r]).transpose(2, 0, 1)
    peak = np.ones_like(T)
    peak[r < .5] = 1/np.sin(T[r < .5])
    sp = np.where(r < .5, .5-r*peak, 0.)
    work = (T+2/np.tan(T/2))/pi
    x = np.linspace(-1.7, 1.7, 1701)
    widths = [.25, .5, .75, 1.]
    openings = [.15, .5, .85]
    d = [[profile(x, t, a) for a in openings] for t in widths]
    np.savez_compressed(DATA/"E04.npz", T_pi=r, s=s, energy=e, traction=p, beta=beta,
                        hardening=s < sp[:, None], peak=peak, peak_s=sp, work=work,
                        x_b=x, profile_T_pi=widths, profile_s=openings, damage=d)
    result = minima()
    (DATA/"E04.json").write_text(json.dumps(result, indent=2, allow_nan=False)+"\n")
    print("minimization", len(result["limit"]), result["failures"])
