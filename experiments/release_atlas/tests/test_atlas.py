"""Numerical regression against the delivered data, theorems and original FE residuals."""
from experiments.release_atlas.data import DATA
import json
import numpy as np
from numpy.testing import assert_allclose as close
from scipy.integrate import quad
from experiments import plane_stress as fe
from experiments.release_atlas import gradients, confinement, irreversibility
from experiments.release_atlas.plane_stress import CASES




def load(name):
    return json.loads((DATA/(name+".json")).read_text())


def test_scaling():
    a = np.load(DATA/"E01.npz")
    close(a["peak"][0], 1.)
    close(a["peak"][1], np.sqrt(.2/a["b"]))
    close(a["traction"][0]+a["w"][0]/2, 1.)
    close(np.trapezoid(a["traction"], a["w"], axis=-1), 1.)
    close(a["surface_w1"][:, -1], [1, .75, 63/1024, 1-(1-.5/np.sqrt(1+1/512))**2,
                                    1-(1-.5/np.sqrt(1.5))**2])
    for i, b in enumerate(a["b"]):
        for j, m in enumerate(a["m"]):
            z = 1-m
            I = quad(lambda t: 1/(np.sin(t)**2+(z*np.cos(t))**2)-1, 0, np.pi/2)[0]
            close(a["w_m"][:, i, j], 2*b*a["a0"][:, i]*a["traction_m"][:, i, j]*I)
            close(a["damage"][i, j].max(), m)
            close(a["damage"][i, j, abs(a["x"]) >= np.pi*b/2], 0.)


def test_inverse_order():
    a = np.load(DATA/"E02.npz")
    width, d, x = a["width"], a["damage"], a["x_b"]
    close(d[:, :, len(x)//2], np.tile(a["m"], (5, 1)), atol=3e-14)
    close(a["increment"], np.diff(d, axis=1))
    close(width[2], np.pi/2, atol=1e-12, rtol=0)
    close(d[2], 1-np.hypot(np.sin(np.minimum(abs(x), np.pi/2)),
          (1-a["m"][:, None])*np.cos(np.minimum(abs(x), np.pi/2))), atol=1e-12)
    assert np.all(np.diff(width[:2]) < 0) and np.all(np.diff(width[3:]) > 0)
    assert np.all(a["increment"][:2].min(axis=2) < 0)
    assert a["increment"][2:].min() >= -1e-12
    for i, p in enumerate(a["p"]):
        for j in (0, 48, 96):
            w, field = irreversibility.reconstruct(p, a["m"][j], x, 4096)
            close(w, width[i, j], atol=1e-12, rtol=0)
            close(field, d[i, j], atol=2e-9, rtol=0)


def test_sampling():
    a = np.load(DATA/"E03.npz")
    j = load("E03")
    assert a["W"].shape == (16, 101) and a["N"][0] == 2
    close(a["W"], 1-a["z"]-a["abs0"], atol=2e-16)
    close(a["Wz"], a["abs1"]-1)
    close(j["one_cell"]["W"], 1-a["z"])
    for row in j["mp"]:
        e, de = gradients.errors(row["N"], row["z"])
        close([e, de], [float(row[k]) for k in ("value_mp", "slope_mp")],
              rtol=2e-11, atol=1e-60)
    paths = j["paths"][-3:]
    for row in paths:
        close([row["c0"], row["c1"]], [-1/16, 1/8], rtol=.01)
    assert paths[0]["e1"] < .001 and paths[2]["e1"] > 8 and max(r["e0"] for r in paths) < .001
    close(paths[1]["e1"], .125, rtol=.001)


def test_material_and_inversion():
    j = load("E03")
    for row in j["fixed_U"]:
        small, large = row["roots"]
        assert small["z"] < large["z"] and small["dg"] < 0 < large["dg"]
        for r in row["roots"]:
            assert r["residual"] < 1e-12
            close(r["dg"], r["fd"], atol=1e-5)
        if row["N"] == 16384:
            close([row["continuum_dg"], small["dg"], large["dg"]],
                  [19.90575, -13.31673, 31.19102], atol=5e-6, rtol=0)
    close([row["continuum_dg"], small["dg"]], [20, -40/3], rtol=.003)
    rows = j["model_C"]
    close([r["estimate"] for r in rows], [.997865, 1.003568, 1.005098], atol=1e-6)
    for r in rows:
        t = r["base"]
        assert t["ds_dg"] > 0 and r["J1"] < r["J"]
        close(t["ds_dg"], [t["adj"], r["equilibrium"]["fd"]], rtol=1e-6)
        close((t["s"]-.11)*t["ds_dg"], r["grad"], atol=1e-10)
        assert max(r[k]["mixed_residual"] for k in ["base", "after", "fit"]) < 1e-9
        close(r["fit"]["s"], .11, atol=1e-10)
        close(.5*(r["after"]["s"]-.11)**2, r["J1"], atol=1e-12)
    assert rows[0]["grad"] > 0 > max(r["grad"] for r in rows[1:])
    close(rows[0]["true_J1"]/rows[0]["true_J"], 1.361, atol=.001)


def test_window():
    a = np.load(DATA/"E04.npz")
    r, s, p, E = a["T_pi"], a["s"], a["traction"], a["energy"]
    assert (p[r < .5, 1] > 1).all() and (p[r >= .5, 1] < 1).all()
    close(p[-1], 1-s)
    close(E[-1], 2*s-s**2)
    close(E[:, -1], a["work"])
    for t, sp, peak in zip(r[r < .5], a["peak_s"], a["peak"]):
        close(confinement.response(t, sp)[1], peak, rtol=1e-12)
    close(2*np.trapezoid(p, s, axis=1), a["work"], atol=3e-4)
    for i, t in enumerate(a["profile_T_pi"]):
        for j, z in enumerate(a["profile_s"]):
            y = 1-a["damage"][i, j]
            K = np.trapezoid(y**-2-1, a["x_b"])
            close(np.pi*z/K, confinement.response(t, z)[1], rtol=3e-5)


def test_minima():
    j = load("E04")
    assert len(j["limit"]) == 78 and len(j["finite"]) == 36
    for u in j["limit"]:
        assert len(u["starts"]) == 2 and u["start_gap"] < 1e-11 and u["start_dp"] < 1e-9
        for e, p, residual, v, eig, status in u["starts"]:
            assert residual < 1e-9 and eig > 0 and 0 < v < 1 and status
            assert -1e-12 <= e-u["energy"] < .002
            assert abs(p-u["traction"]) < .006
    for k in ("gap", "traction_error"):
        e = [max(abs(u[k]) for u in j["limit"] if u["N"] == n) for n in (32, 64, 128)]
        assert e[2] < .32*e[1] < .32**2*e[0]


def test_poisson():
    for case in "ABI":
        for n in (32, 64):
            row = load(f"E05/{case}{n}")
            q = 1-row["nu"]**2
            for m in row["steps"]:
                close(m["w_mm"], m["delta_mm"]-m["T_MPa"]*row["intact_compliance"], atol=1e-12)
                assert abs(m["s"]+m["w_wc"]/q-1) < 2.6/n**2
                assert abs(m["area_G"]-q*(1-(1-m["d0"])**2)) < 2/n**2
                assert m["transverse_d"] < 1e-7
    close(load("E05/C64")["steps"][5]["transverse_d"], .020862, atol=1e-6)


def test_full_fields():
    # Rebuild the full domain independently from serialized displacements and damage.
    for c, (nu, bc, b, height) in CASES.items():
        for n in (32, 64):
            r = load(f"E05/{c}{n}")
            assert all(max(m["Ru"], m["KKT"]) < 1e-8 for m in r["steps"])
            f = fe.Strip(float(b), nu, bc, n, H=float(height), full=True)
            for phase in (.5, .8):
                m = next(v for v in r["steps"] if v["d0"] == phase)
                with np.load(DATA/"E05"/m["field"]) as a, np.load(DATA/"E05"/m["mesh"]) as g:
                    close(g["nodes"], np.c_[f.xx, f.yy])
                    close(g["cells"], fe.MeshQuad.init_tensor(f.x, f.y).t.T)
                    close(g["gauss_x"], f.qx)
                    close(g["gauss_y"], f.N@f.yy)
                    close(g["weight"], f.dx)
                    d = a["d"]
                    state = np.r_[a["ux_mm"]/fe.EPS, a["uy_mm"]/fe.EPS, d]
                    R, _, (_, xx, yy, xy) = f.residual(state)
                    assert max(fe.maxnorm(R[f.rows])/height, f.errors(state, R, a["lower"])[1],
                               abs(R[2*f.nn+f.d0])/f.volumes[f.d0]) < 1e-8
                    close(fe.FT*R[:2*f.nn].reshape(2, -1), a["force_N"], atol=1e-10)
                    close(f.reaction(R)*height*fe.FT, m["reaction_N"], atol=1e-9)
                    close(a["Rd"], R[2*f.nn:]/f.volumes, atol=1e-9)
                    assert max(abs(a["kkt"])) < 1e-8
                    for k, v in zip(("xx", "yy", "xy", "major"),
                                    (xx, yy, xy, (xx+yy+np.hypot(xx-yy, 2*xy))/2)):
                        close(a[k], fe.FT*v, atol=1e-9)
                    close(d[f.d0], phase)
                    close(np.ptp(d[f.nod], axis=1).max(), m["transverse_d"], atol=1e-12)
                    t = np.minimum(abs(f.xx)/b, np.pi/2)
                    close(a["delta_d"], d-1+np.hypot(np.sin(t), (1-phase)*np.cos(t)), atol=1e-12)
            del f
