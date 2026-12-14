"""Independent checks of the plane-stress reduction and the archived 2D solve."""
import json
from pathlib import Path

import sympy as sp

archive = Path(__file__).resolve().parents[2] / "experiments" / "plane_stress.json"


def test_effective_stress_and_drives():
    E, nu, A, T, d = sp.symbols("E nu A T d", positive=True)
    q = 1 - nu**2
    omega = (1-d)**2/((1-d)**2 + A*d*(2-d))
    # Compliance in the normal block, with nominal lateral reaction inferred.
    C = sp.Matrix([[1, -nu], [-nu, 1]])/E
    R = sp.Symbol("R")
    strain = C @ sp.Matrix([T, R])/omega
    reaction, = sp.solve(strain[1], R)
    assert reaction == T*nu
    eps = strain.subs(R, reaction)
    assert sp.cancel(eps[0] - q*T/(E*omega)) == 0
    sigma_eff = C.inv() @ eps
    assert sp.cancel(sigma_eff[0]-T/omega) == 0
    assert sp.cancel(sigma_eff[1]-nu*T/omega) == 0
    yh = -omega.diff(d)*sigma_eff[0]**2/(2*E)
    yv = -omega.diff(d)*eps.dot(sigma_eff)/2
    assert sp.cancel(yh - T**2*A/(E*(1-d)**3)) == 0
    assert sp.cancel(yv - q*yh) == 0


def test_curvature_fixed_nominal_stress():
    """Differentiate at fixed T before imposing any active balance."""
    E, T, A, b, nu, z = sp.symbols("E T A b nu z", positive=True)
    x = sp.Symbol("x", real=True)
    k = z**2 + (1-z**2)*sp.sin(x/b)**2
    e = T/E * (1-A + A/k)
    curvature = -nu * sp.diff(e, x, 2).subs(x, 0)
    assert sp.factor(curvature - 2*nu*T*A*(1-z**2)/(E*b**2*z**4)) == 0
    benchmark = {E: 1, T: 1, A: 1, b: 1, nu: sp.Rational(1, 5), z: sp.Rational(1, 2)}
    assert curvature.subs(benchmark) == sp.Rational(24, 5)
    assert sp.simplify(curvature.subs({nu: 0})) == 0
    # The spatial second derivative carries a factor of two.
    assert (curvature*z).subs(benchmark) == sp.Rational(12, 5)


def test_curvature_on_active_branch():
    E, F, A, b, nu, z = sp.symbols("E F A b nu z", positive=True)
    x = sp.Symbol("x", real=True)
    integrity_sq = 1 - (1-z**2)*sp.cos(x/b)**2
    omega = integrity_sq / (integrity_sq + A*(1-integrity_sq))
    value = -nu * sp.diff(F*z/(E*omega), x, 2).subs(x, 0)
    assert sp.factor(value - 2*nu*F*A*(1-z**2)/(E*b**2*z**3)) == 0
    assert value.subs({E: 1, F: 2, A: 1, b: 1, nu: sp.Rational(1, 5),
                       z: sp.Rational(1, 2)}) == sp.Rational(24, 5)


def test_curvature_and_opening():
    t, z, A, b, nu, E, F = sp.symbols("t z A b nu E F", positive=True)
    v2 = z**2 + (1-z**2)*sp.sin(t)**2
    e = F*z/E*(1 + A*(1/v2-1))
    assert sp.factor(-nu*e.diff(t, 2).subs(t, 0)/b**2
                     - 2*nu*F*A*(1-z**2)/(E*b**2*z**3)) == 0
    # tan(t) substitution on the open right half; no arctangent branch crossing.
    r = sp.Symbol("r", positive=True)
    extra = sp.cancel(((1/v2-1)/(1+r**2)).subs(sp.sin(t)**2, r**2/(1+r**2)))
    primitive = sp.atan(r/z)/z - sp.atan(r)
    assert sp.cancel(primitive.diff(r)-extra) == 0
    I = sp.limit(primitive, r, sp.oo) - primitive.subs(r, 0)
    assert sp.simplify(2*b*F*z*A/E*I - sp.pi*b*F*A/E*(1-z)) == 0


def test_signed_power_balance():
    E, G, L, F, nu, z, w = sp.symbols("E G L F nu z w", positive=True)
    q = 1 - nu**2
    T = F*z
    opening = 2*q*G/F*(1-z)
    delta = L*q*T/E + opening
    external = F*delta.subs(z, 1)/2 + sp.integrate(T*delta.diff(z), (z, 1, z))
    area = sp.integrate(F*(1-F*w/(2*q*G)), (w, 0, opening))
    assert sp.simplify(external - T*delta/2 - q*G*(1-z)) == 0
    assert sp.simplify(area - T*opening/2 - q*G*(1-z)) == 0
    assert sp.simplify(area.subs(z, 0) - q*G) == 0


def test_all_2d_equilibria():
    data = json.loads(archive.read_text())
    assert (data["E"], data["Gf"], data["ft"], data["L"]) == (30000, .008, 3., 200.)
    paths = data["paths"]
    assert len(paths) == 66 and sum(len(p["steps"]) for p in paths) == 806
    for p in paths:
        for row in p["steps"]:
            for k in ("Ru", "KKT", "center_Rd", "active_Rd", "complementarity",
                      "healing", "global_balance", "column_balance", "elastic_balance"):
                assert 0 <= row[k] < 1.e-7, (k, row[k])
            assert 0 < row["max_d"] < 1
            assert abs(row["delta_mm"]-row["w_mm"]-row["T_MPa"]*p["intact_compliance"]) < 1.e-9
        if p["purpose"] in {"main", "variational", "grip"}:
            full = p["full_d05"]
            assert max(full[k] for k in ("full_Ru", "full_KKT", "full_center")) < 1.e-7
            assert max(p["tangent_d05"][k] for k in ("relative_mech", "relative_phase")) < 2.e-6


def test_side_boundary_and_refinement():
    paths = json.loads(archive.read_text())["paths"]
    for b in (5., 10.):
        for bc, nu in (("free", 0.), ("confined", .2), ("free", .2)):
            runs = sorted([r for r in paths if r["purpose"] == "main" and r["b"] == b
                           and r["bc"] == bc and r["nu"] == nu], key=lambda p: p["n"])
            assert [p["n"] for p in runs] == [8, 16, 32, 64]
            sol = [next(v for v in p["steps"] if v["d0"] == .5) for p in runs]
            direct = runs[-1]["lift_d05"]["continuous"]
            assert abs(direct["top_traction_MPa"] - 1.5*nu) < 1.e-9
            assert direct["KKT"] < 2.e-8
            if bc == "confined" or nu == 0:
                err = [abs(v["s"]-.5)+abs(v["w_wc"]-.5*(1-nu**2)) for v in sol]
                assert all(a > b_ > 0 for a,b_ in zip(err, err[1:]))
                assert err[-1] < .0002
            else:
                assert abs(sol[-1]["top_traction_MPa"]) < 1.e-8
                assert sol[-1]["shear_max_MPa"] > .01 and sol[-1]["transverse_d"] > .003
                assert abs(sol[-1]["s"]-sol[-2]["s"]) < .0001
