#!/usr/bin/env bash
set -eu
render="$(dirname "$0")/../upstream/3d/render3d.py"
for layout in dendrite protein-fibers; do
  if [[ "$layout" = dendrite ]]; then
    w=2160 h=2700 folder=Dendrite
  else
    w=3200 h=1800 folder=Protein-Fibers
  fi
  python "$render" --data "$1/$layout-phase.json" --out "$2/$folder/$layout-3d.mp4" \
    --width "$w" --height "$h" --duration 36 --fps 30 --supersample 1.5
done
