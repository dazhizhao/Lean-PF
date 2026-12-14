"""Plane stress hybrid Rankine continuation. Save nominal stresses without projection."""
from concurrent.futures import ProcessPoolExecutor
from .data import WORK
import json
from experiments import plane_stress as fe
import numpy as np

DATA = WORK / "E05"
CASES = dict(A=(0., "free", 5, 10), B=(.2, "confined", 5, 10),
             C=(.2, "free", 5, 10), D=(.2, "free", 10, 10),
             E=(.2, "free", 5, 5), F=(.2, "free", 5, 20),
             G=(.2, "free", 10, 20), H=(.4, "free", 5, 10),
             I=(.4, "confined", 5, 10))
TOL = 1e-8


def reflect(q, z, prior):
    f = fe.Strip(q.b, q.nu, q.bc, q.n, q.H, full=True)
    ix = np.searchsorted(q.x, abs(f.xx))
    iy = np.searchsorted(q.y, abs(f.yy))
    ids = q.nod[ix, iy]
    ux, uy, d = np.split(z, 3)
    state = np.r_[np.sign(f.xx)*ux[ids], np.sign(f.yy)*uy[ids], d[ids]]
    return f, state, prior[ids]


def ensure_mesh(path, arrays):
    if not path.exists():
        np.savez_compressed(path, **arrays)
        return
    with np.load(path, allow_pickle=False) as saved:
        if set(saved.files) != set(arrays) or any(
                saved[k].dtype != v.dtype or not np.array_equal(saved[k], v)
                for k,v in arrays.items()):
            raise ValueError(f"Inconsistent tensor mesh or quadrature: {path.name}")


def snapshot(q, z, prior, d0, nominal):
    f, state, lower = reflect(q, z, prior)
    R, _, (_, xx, yy, xy) = f.residual(state)
    rd = R[2*f.nn:] / f.volumes
    ux, uy, d = np.split(state, 3)
    pg = np.minimum(d-lower, rd)
    checks = dict(full_Ru=fe.maxnorm(R[f.rows])/f.H,
                  full_KKT=fe.maxnorm(pg[f.mask]), full_center=abs(rd[f.d0]),
                  full_reaction_error=abs(f.reaction(R)-nominal))
    if not all(np.isfinite(x) and x < TOL for x in checks.values()):
        raise ArithmeticError(checks)
    mesh = f"mesh_b{int(q.b)}_H{int(q.H)}_N{q.n}.npz"
    # Same tensor mesh and quadrature for all cases of a given geometry.
    cells = fe.MeshQuad.init_tensor(f.x, f.y).t.T
    ensure_mesh(DATA/mesh, dict(x=f.x, y=f.y, nodes=np.c_[f.xx, f.yy],
                            cells=cells, node_id=f.nod, gauss_x=f.qx,
                            gauss_y=f.N@f.yy, weight=f.dx))
    t = np.minimum(abs(f.xx)/f.b, np.pi/2)
    ref = 1-np.hypot(np.sin(t), (1-d0)*np.cos(t))
    name = f"{q.key}_d{int(100*d0)}.npz"
    np.savez_compressed(DATA/name, ux_mm=ux*fe.EPS, uy_mm=uy*fe.EPS,
                        d=d, lower=lower, delta_d=d-ref,
                        xx=fe.FT*xx, yy=fe.FT*yy, xy=fe.FT*xy,
                        major=fe.FT*.5*(xx+yy+np.hypot(xx-yy, 2*xy)),
                        force_N=fe.FT*R[:2*f.nn].reshape(2, -1),
                        free_rows=f.rows, Rd=rd, kkt=pg[f.mask], phase_mask=f.mask)
    return dict(**checks, mesh=mesh, field=name, full_ny=len(f.y)-1,
                full_nx=len(f.x)-1, full_nodes=f.nn, full_s=f.reaction(R))


class Recorder(fe.Strip):
    def solve(self, damage, init, lower, tol=2e-9):
        try:
            if self.coarse and not np.any(lower):
                from scipy.interpolate import RegularGridInterpolator
                a = fe.Strip(self.b, self.nu, self.bc, self.n//2, self.H)
                seed, its = a.solve(damage, a.seed(damage), np.zeros(a.nn))
                init = np.concatenate([
                    RegularGridInterpolator((a.x, a.y), field[a.nod])((self.xx, self.yy))
                    for field in np.split(seed, 3)])
                self.events.append(dict(predictor_n=a.n, d0=damage, newton=its))
            return super().solve(damage, init, lower, tol)
        except ArithmeticError as exc:
            self.events.append(dict(d0=damage, failure=str(exc)))
            raise

    def measures(self, z, lower, exact=None):
        m = super().measures(z, lower, exact)
        # path() first probes two analytical candidates. Only solved steps have history.
        d0 = float(z[2*self.nn+self.d0])
        if exact is None and np.any(lower > 0):
            if not all(np.isfinite(m[k]) and m[k] < TOL for k in
                       ("Ru", "KKT", "center_Rd", "active_Rd", "neg_Rd")):
                raise ArithmeticError((d0, m))
            if d0 in (.5, .8):
                m.update(snapshot(self, z, lower, d0, m["s"]))
        return m


def solve_case(job):
    case, n = job
    nu, bc, b, height = CASES[case]
    q = Recorder(float(b), nu, bc, n, H=float(height))
    q.key, q.events = f"{case}{n}", []
    fine = tuple(i/40 for i in range(1, 33))
    for q.coarse, levels in [(False, fe.LEVELS[:10]), (False, fine),
                             (True, fe.LEVELS[:10]), (True, fine)]:
        try:
            row = fe.path(q, levels, irreversible=True)
            for m in row["steps"]:
                if not all(np.isfinite(m[k]) and m[k] < TOL for k in ("Ru", "KKT")):
                    raise ArithmeticError(m)
            break
        except ArithmeticError as exc:
            q.events.append(dict(levels=levels, failure=str(exc)))
            print(q.key, "retry", q.events[-1], flush=True)
    else:
        raise ArithmeticError(q.events)
    row.update(case=case, events=q.events, ny_half=len(q.y)-1)
    (DATA/(q.key+".json")).write_text(json.dumps(row, indent=2, allow_nan=False)+"\n")
    print(q.key, row["steps"][-1]["full_KKT"], q.events, flush=True)


def compute():
    DATA.mkdir(parents=True, exist_ok=True)
    # One worker per resolution avoids concurrent writes to shared meshes.
    with ProcessPoolExecutor(2) as pool:
        list(pool.map(batch, (32, 64)))
    analytic()


def analytic():
    curves = []
    for nu in (0., .2, .4):
        q = 1-nu**2
        curves.append(dict(nu=nu, q=q, wc_mm=q*fe.WC, area_N_mm=q*fe.GF,
                           w_mm=np.linspace(0, q*fe.WC, 101).tolist(),
                           T_MPa=np.linspace(fe.FT, 0, 101).tolist()))
    (DATA/"analytical.json").write_text(json.dumps(curves, indent=2)+"\n")


def batch(n):
    for case in CASES:
        solve_case((case, n))
