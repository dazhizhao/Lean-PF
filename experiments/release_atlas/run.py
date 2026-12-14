"""Compute safely into output/recomputed, or redraw archived or recomputed data."""
import argparse
import os
import subprocess
import sys
from . import data

GROUPS = dict(E01="scaling", E02="irreversibility", E03="gradients",
              E04="confinement", E05="plane_stress")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("groups", nargs="*", metavar="E01..E05")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--plot-only", action="store_true")
    modes.add_argument("--compute-only", action="store_true")
    parser.add_argument("--source", choices=("archived","recomputed"))
    parser.add_argument("--font", choices=("Times New Roman","Liberation Serif"), default="Times New Roman")
    args = parser.parse_args()
    groups = args.groups or list(GROUPS)
    if set(groups)-GROUPS.keys() or len(groups)!=len(set(groups)):
        parser.error("choose distinct groups from "+", ".join(GROUPS))
    if args.source and not args.plot_only:
        parser.error("--source applies to --plot-only")
    for key in ("OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
        os.environ[key] = "1"
    if not args.plot_only:
        with data.staging(data.COMPUTED, preserve=len(groups)<5) as stage:
            for group in groups:
                print("Computing",group,flush=True)
                code = f"from experiments.release_atlas.{GROUPS[group]} import compute; compute()"
                subprocess.run([sys.executable,"-c",code],
                               env=dict(os.environ, LEANPF_WORK=str(stage)),check=True)
            data.validate(stage, groups)
            data.regress(stage, groups)
        if args.compute_only:
            return
    archived = args.plot_only and (args.source == "archived" or
               (not args.source and data.ARCHIVE.exists()))
    folder = data.ARCHIVE if archived else data.COMPUTED
    if args.plot_only:
        data.validate(folder, groups, archived)
        if not archived:
            data.regress(folder, groups)
    from . import plots
    plots.render(folder, groups, args.font)


if __name__ == "__main__":
    main()
