#!/usr/bin/env bash
# Static proof atlases by default. --full adds the offline explorer and movies.
set -euo pipefail
viz="$(cd "$(dirname "$0")" && pwd -P)"
repo="$(dirname "$viz")"
cd "$repo"
mode="${1:---static}"
case "$mode" in
    --static|--full) ;;
    *) echo "Usage: bash visualization/build.sh [--static|--full]" >&2; exit 2 ;;
esac
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
if [[ -z "${FONTS:-}" ]]; then
    for fonts in /Applications/LibreOffice.app/Contents/Resources/fonts/truetype /usr/share/fonts/truetype/liberation2 /usr/share/fonts/truetype/liberation; do
        if [[ -f "$fonts/LiberationSans-Regular.ttf" ]]; then FONTS="$fonts"; break; fi
    done
fi
if [[ ! -f "${FONTS:-}/LiberationSans-Regular.ttf" || ! -f "${FONTS:-}/LiberationSans-Bold.ttf" ]]; then
    echo "Set FONTS to the directory containing Liberation Sans Regular and Bold TTFs." >&2
    exit 1
fi
export FONTS
tmp="$(mktemp -d "${TMPDIR:-/tmp}/leanpf-render.XXXXXXXX")"
tmp="$(cd "$tmp" && pwd -P)"
trap 'rm -rf -- "$tmp"' EXIT
tools="$tmp/tools"
out="$repo/output/atlas"
mkdir -p "$tools" "$out"
for f in LICENSE NOTICE adapters config upstream requirements.txt; do
    cp -R "$viz/$f" "$tools/"
done
uv venv --python 3.12 "$tmp/env"
export PATH="$tmp/env/bin:$PATH"
uv pip install --python "$tmp/env/bin/python" -r "$tools/requirements.txt"
python -m playwright install --only-shell chromium
if [[ "$mode" == --full ]]; then
    (cd "$tools/upstream/3d/explorer" && npm ci --no-audit --no-fund)
    python "$tools/upstream/3d/rebuild_3d.py" --repo "$repo" --out "$tmp/geo" \
        --target LeanPF --potential LeanPF.Examples.PhaseField --labels "$tools/config/labels.json" \
        --layout all --palette phase --require-clean --explorer
    cp "$tmp/geo/explorer.html" "$out/"
fi
for layout in dendrite protein-fibers; do
    stage="$tmp/geo/source-$layout"
    if [[ "$mode" == --static ]]; then
        python "$tools/upstream/atlas.py" --repo "$repo" --layout "$layout-strong" \
            --palette phase --svg-only --out "$stage"
    fi
    if [[ "$layout" = dendrite ]]; then
        folder=Dendrite extension=svg
    else
        folder=Protein-Fibers extension=print.svg
    fi
    mkdir -p "$out/$folder"
    dest="$out/$folder/$layout"
    cp "$stage/$layout-strong-phase.$extension" "$dest.svg"
    python "$tools/adapters/print_atlas.py" "$dest.svg" "$dest"
done
if [[ "$mode" == --full ]]; then
    if [[ "${CHECK_BROWSER:-0}" = 1 ]]; then
        python "$tools/adapters/browser_test.py" "$out/explorer.html" "$repo" "$tmp/checks"
    fi
    bash "$tools/adapters/movies.sh" "$tmp/geo" "$out"
    python "$tools/adapters/manifest.py" "$repo" "$tmp/geo" "$out"
fi
echo "Rendered proof atlas files in output/atlas"
