#!/usr/bin/env python3
# Lean-PF adaptation of LAMM MIT visualization. Changes recorded in NOTICE.
"""Regenerate shared 3D movie/explorer geometry from a local Lean checkout."""
import argparse
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ATLAS = HERE.parent / "atlas.py"
TARGET = "LeanPF"
POTENTIAL = "LeanPF.Examples.PhaseField"
LAYOUTS = ("dendrite", "protein-fibers")
PALETTES = ("phase", "noctilux", "prism", "ultraviolet", "volcanic")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--target", default=TARGET)
    p.add_argument("--potential", default=POTENTIAL)
    p.add_argument("--source-dir", action="append", default=[])
    p.add_argument("--labels", type=Path)
    p.add_argument("--layout", choices=("all", *LAYOUTS), default="all")
    p.add_argument("--palette", choices=PALETTES, default="phase")
    p.add_argument("--require-clean", action="store_true")
    p.add_argument("--movies", action="store_true", help="Render rotating, dependency-ordered 3D movies.")
    p.add_argument("--explorer", action="store_true", help="Build one offline HTML using the generated datasets. Run npm ci in explorer/ first.")
    p.add_argument("--duration", type=float, default=36)
    p.add_argument("--fps", type=int, default=24)
    p.add_argument("--movie-scale", type=float, default=1.0, help="Scale both film dimensions (smaller for test renders).")
    a = p.parse_args()
    repo, out = a.repo.resolve(), a.out.resolve()
    if out.is_relative_to(repo):
        p.error("Choose an output directory outside the Lean checkout.")
    if a.duration <= 7 or a.fps < 1 or not .1 <= a.movie_scale <= 2:
        p.error("Duration must exceed 7 s, FPS must be positive, and movie scale must be between .1 and 2.")
    if a.explorer and not (HERE / "explorer/node_modules/esbuild").is_dir():
        p.error("Explorer dependencies are not installed; first run npm ci in viz/3d/explorer.")
    out.mkdir(parents=True, exist_ok=True)
    def run(*args):
        subprocess.run([sys.executable, *map(str, args)], check=True)
    sources = []
    previous = None
    for layout in LAYOUTS if a.layout == "all" else (a.layout,):
        stem = layout + "-strong-" + a.palette
        data = out / (layout + "-" + a.palette + ".json")
        stage_out = out / ("source-" + layout)
        args = [ATLAS, "--repo", repo, "--target", a.target, "--potential", a.potential,
                "--layout", layout + "-strong", "--palette", a.palette, "--svg-only",
                "--out", stage_out]
        if a.require_clean:
            args += ["--require-clean"]
        if a.labels:
            args += ["--labels", a.labels.resolve()]
        for d in a.source_dir:
            args += ["--source-dir", d]
        run(*args)
        manifest_path = stage_out / "atlas-manifest.json"
        manifest = json.loads(manifest_path.read_text())
        identity = tuple(manifest[k] for k in ("source_commit", "source_tree_dirty", "source_content_sha256", "target", "potential"))
        if previous is not None and previous != identity:
            raise RuntimeError("Lean checkout changed between the two 3D layouts. Rerun on a stable checkout.")
        previous = identity
        run(HERE / "atlas3d.py", "--svg", stage_out / (stem + ".svg"),
            "--imports", stage_out / "modules_full.json",
            "--declarations", stage_out / "declarations.json",
            "--provenance", manifest_path, "--layout", layout, "--palette", a.palette,
            "--target", a.target, "--potential", a.potential, "--out", data)
        sources.append(data)
    if a.explorer:
        run(HERE.parent.parent / 'adapters/inventory.py', repo, out / 'proofs.json')
        subprocess.run(["node", str(HERE / "explorer/build.mjs"), "--out",
                        str(out / "explorer.html"), str(out / "proofs.json"), *map(str, sources)], check=True)
    if a.movies:
        for data in sources:
            layout = json.loads(data.read_text())["layout"]
            w, h = (1080, 1350) if layout == "dendrite" else (1600, 900)
            w, h = (max(2, int(x*a.movie_scale)//2*2) for x in (w, h))
            run(HERE / "render3d.py", "--data", data, "--out", out/(layout+"-3D.mp4"),
                "--width", w, "--height", h, "--duration", a.duration, "--fps", a.fps,
                "--supersample", 1.38)
    print("3D data and requested exports:", out)


if __name__ == "__main__":
    main()
