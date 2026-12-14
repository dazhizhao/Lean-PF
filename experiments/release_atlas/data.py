"""Canonical data inventory and locations for read-only archives and new runs."""
from pathlib import Path
import os
import json
import shutil
import tempfile
import subprocess
import sys
from contextlib import contextmanager

ROOT = Path(__file__).resolve().parent
OUTPUT = ROOT.parents[1]/"output"
ARCHIVE = OUTPUT/"archived"
COMPUTED = OUTPUT/"recomputed"
DATA = Path(os.environ.get("LEANPF_DATA", ARCHIVE))
WORK = Path(os.environ.get("LEANPF_WORK", OUTPUT/"scratch"))
TESTS = {"E01":"test_scaling", "E02":"test_inverse_order",
         "E03":"test_sampling or test_material_and_inversion",
         "E04":"test_window or test_minima or test_finite_scale","E05":"test_poisson or test_full_fields"}


@contextmanager
def staging(destination, preserve=False):
    """Validate a whole run before replacing the preceding successful result."""
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=destination.parent) as tmp:
        new, prev = Path(tmp)/"new", Path(tmp)/"previous"
        if preserve and destination.exists():
            shutil.copytree(destination, new)
        else:
            new.mkdir()
        yield new
        if destination.exists():
            destination.rename(prev)
        try:
            new.rename(destination)
        except BaseException:
            if prev.exists():
                prev.rename(destination)
            raise


def regress(folder, groups):
    env = dict(os.environ, LEANPF_DATA=str(folder))
    subprocess.run([sys.executable, "-m", "pytest", "-q", str(ROOT/"tests"),
                    "-k", " or ".join(TESTS[k] for k in groups)], env=env, check=True)


def finite_json(item):
    import math
    if isinstance(item, dict):
        return all(map(finite_json,item.values()))
    if isinstance(item, list):
        return all(map(finite_json,item))
    return not isinstance(item,float) or math.isfinite(item)


def validate(folder, groups=tuple(TESTS), archived=False):
    """Verify the inventory before any plot, extraction or scientific regression."""
    import hashlib
    import numpy as np
    manifest = json.loads((ROOT/"manifest.json").read_text())
    files = {k.removeprefix("data/"):v for k,v in manifest["files"].items()}
    expected = {k for k in files if k[:3] in groups}
    actual = {p.relative_to(folder).as_posix() for p in folder.rglob("*") if p.is_file()}
    if not folder.is_dir():
        raise FileNotFoundError("Install the release ZIP with python -m experiments.release_atlas.data or compute the requested groups.")
    if not expected <= actual or actual-files.keys():
        raise ValueError(f"Data inventory mismatch: {expected-actual}, {actual-files.keys()}")
    for name in sorted(expected):
        entry, path = files[name], folder/name
        if archived and hashlib.sha256(path.read_bytes()).hexdigest()!=entry["sha256"]:
            raise ValueError(f"SHA-256 mismatch: {name}")
        if name.endswith(".npz"):
            with np.load(path, allow_pickle=False) as arrays:
                if set(arrays.files)!=entry["arrays"].keys():
                    raise ValueError(f"Array inventory mismatch: {name}")
                for key,shape in entry["arrays"].items():
                    a=arrays[key]
                    if list(a.shape)!=shape or not np.isfinite(a).all():
                        raise ValueError(f"Invalid array: {name}/{key}")
        else:
            row=json.loads(path.read_text())
            if not finite_json(row):
                raise ValueError(f"Nonfinite value in {name}")
            if name.startswith("E05/") and name!="E05/analytical.json":
                group=Path(name).stem
                if row["case"]+str(row["n"])!=group or not row["irreversible"]:
                    raise ValueError(f"Unexpected case in {name}")
                for key,value in manifest["E05"]["grid"][group].items():
                    if isinstance(value,str):
                        if row[key]!=value:
                            raise ValueError(f"Boundary condition mismatch: {name}")
                    elif not np.isclose(row[key],value,rtol=1e-12,atol=1e-14):
                        raise ValueError(f"Parameter mismatch: {name}/{key}")
                levels = [m["d0"] for m in row["steps"]]
                if levels not in ([.05,.10,.20,.30,.40,.50,.60,.70,.75,.80],
                                  [i/40 for i in range(1,33)]):
                    raise ValueError(f"Incomplete loading path: {name}")
                for step in row["steps"]:
                    if not all(0 <= step[k] < 1e-8 for k in ("Ru","KKT")):
                        raise ValueError(f"Unconverged step in {name}")
                    if step["d0"] in (.5,.8):
                        if not all(0 <= step[k] < 1e-8 for k in
                                   ("full_Ru","full_KKT","full_center","full_reaction_error")):
                            raise ValueError(f"Invalid full-domain state in {name}")
                        target = f"{group}_d{int(100*step['d0'])}.npz"
                        mesh = f"mesh_b{int(row['b'])}_H{int(row['H'])}_N{row['n']}.npz"
                        if step["field"]!=target or step["mesh"]!=mesh:
                            raise ValueError(f"Incorrect snapshot association in {name}")
                        if any("E05/"+step[k] not in expected for k in ("field","mesh")):
                            raise ValueError(f"Unknown field or mesh in {name}")
    print("Verified",len(expected),"files in",folder,flush=True)


def unpack(path, destination=ARCHIVE):
    """Read only the explicitly listed ZIP members. Trust the versioned local manifest."""
    from zipfile import ZipFile
    catalog = (ROOT/"manifest.json").read_bytes()
    entries = json.loads(catalog)["files"]
    with ZipFile(path) as z, staging(destination) as dest:
        if sorted(z.namelist()) != sorted(["manifest.json", *entries]):
            raise ValueError("Unexpected or missing ZIP members")
        if z.getinfo("manifest.json").file_size != len(catalog) or z.read("manifest.json")!=catalog:
            raise ValueError("Data manifest does not match this release")
        for name,entry in entries.items():
            if z.getinfo(name).file_size != entry["bytes"]:
                raise ValueError(f"Unexpected file length: {name}")
            target = dest/Path(name).relative_to("data")
            target.parent.mkdir(exist_ok=True)
            with z.open(name) as reader, target.open("wb") as writer:
                shutil.copyfileobj(reader,writer)
        validate(dest, archived=True)


def main():
    import argparse
    parser = argparse.ArgumentParser(description="Install the v1.0.0 data ZIP from a file or HTTPS URL.")
    parser.add_argument("source", nargs="?")
    parser.add_argument("--check", action="store_true", help="Verify all archived files")
    args = parser.parse_args()
    if args.check and not args.source:
        validate(ARCHIVE, archived=True)
    elif args.source and not args.check:
        if args.source.startswith("https://"):
            from urllib.request import urlopen
            with tempfile.TemporaryFile() as stream, urlopen(args.source, timeout=120) as response:
                shutil.copyfileobj(response,stream)
                unpack(stream)
        else:
            unpack(args.source)
        print("Installed verified data in output/archived")
    else:
        parser.error("Provide a ZIP path, HTTPS URL or --check")


if __name__ == "__main__":
    main()
