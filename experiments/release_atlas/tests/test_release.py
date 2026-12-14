"""Regression checks for data handling and independent numerical acceptance."""
import json
import numpy as np
import pytest
from experiments.release_atlas import data, plane_stress
from experiments import confinement


def test_failed_run_preserves_previous_results(tmp_path):
    dest = tmp_path/"computed"
    dest.mkdir()
    good = dest/"F64.json"
    good.write_bytes(b"accepted")
    with pytest.raises(ArithmeticError):
        with data.staging(dest, preserve=True) as scratch:
            (scratch/"F64.json").write_bytes(b"failed")
            raise ArithmeticError("failed iteration")
    assert good.read_bytes() == b"accepted"


def test_mesh_consistency(tmp_path):
    path = tmp_path/"mesh.npz"
    a = {"weight":np.array([1.,2.]), "cells":np.array([[0,1]])}
    plane_stress.ensure_mesh(path,a)
    plane_stress.ensure_mesh(path,a)
    with pytest.raises(ValueError, match="Inconsistent"):
        plane_stress.ensure_mesh(path, dict(a,weight=np.array([2.,1.])))
    with np.load(path) as saved:
        np.testing.assert_array_equal(saved["weight"],a["weight"])


def test_scientific_and_archive_checks(tmp_path):
    with pytest.raises(ValueError, match="inventory"):
        data.validate(tmp_path,["E01"])
    with np.load(data.DATA/"E01.npz") as base:
        arrays = dict(base)
    arrays["peak"][0,0] += 1e-15
    path = tmp_path/"E01.npz"
    np.savez(path, **arrays)
    data.validate(tmp_path,["E01"])
    with pytest.raises(ValueError,match="SHA-256"):
        data.validate(tmp_path,["E01"],True)
    arrays["peak"][0,0] = np.nan
    np.savez(path,**arrays)
    with pytest.raises(ValueError,match="Invalid array"):
        data.validate(tmp_path,["E01"])
    arrays["peak"] = arrays["peak"].ravel()
    np.savez(path,**arrays)
    with pytest.raises(ValueError,match="Invalid array"):
        data.validate(tmp_path,["E01"])


def test_zero_compliance():
    with pytest.raises(ArithmeticError,match="compliance"):
        confinement.p1(np.ones(7),np.pi/2,1.,.2)


def test_finite_scale_against_baseline():
    computed=json.loads((data.DATA/"E04.json").read_text())["finite"]
    old=json.loads((data.ROOT.parent/"confinement.json").read_text())["p1"]
    baseline=[r for r in old if r["k"]<1]
    assert len(computed)==len(baseline)==36
    for u,v in zip(computed,baseline,strict=True):
        for key,x in u.items():
            np.testing.assert_allclose(x,v["s" if key=="end_gap" else key],rtol=1e-9,atol=1e-11)
