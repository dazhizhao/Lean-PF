"""Render scientific figures from verified data via release_atlas.run."""
import hashlib
import json
import math
from pathlib import Path
import os

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import font_manager as fm, patheffects
from matplotlib.colors import LinearSegmentedColormap, LogNorm, Normalize
from matplotlib.contour import ContourSet
from matplotlib.lines import Line2D
from matplotlib.mathtext import MathTextParser
from matplotlib.patches import Circle, Rectangle
from matplotlib.text import Text
from matplotlib.ticker import LogFormatterMathtext, NullLocator
import numpy as np
from PIL import Image, ImageDraw, ImageFont

from .data import OUTPUT

OUT = OUTPUT/"figures"
PRIMARY = {"E01_calibration":"scaling", "E03_paths":"gradients",
           "E04_response":"confinement", "E05_combined":"plane-stress"}


def data(name):
    return json.loads((DATA/(name+".json")).read_text())


def fields(row, phase):
    step = next(m for m in row["steps"] if m["d0"] == phase)
    for k in ("Ru", "KKT", "full_Ru", "full_KKT", "full_center", "full_reaction_error"):
        if not 0 <= step[k] < 1e-8:
            raise ValueError((step["field"], k))
    with np.load(DATA/"E05"/step["mesh"]) as g, np.load(DATA/"E05"/step["field"]) as f:
        x, y = g["x"], g["y"]
        u = {k: f[k][g["node_id"]].T for k in ("d", "delta_d")}
        centers = g["nodes"][g["cells"]].mean(axis=1)
        i = np.searchsorted(x, centers[:, 0])-1
        j = np.searchsorted(y, centers[:, 1])-1
        w = g["weight"].reshape(-1, 9)
        for k in ("xx", "yy", "xy"):
            u[k] = np.empty((len(y)-1, len(x)-1))
            u[k][j, i] = (w*f[k].reshape(-1, 9)).sum(axis=1)/w.sum(axis=1)
        return x, y, u


PURPLE, INDIGO, BLUE, TEAL = "#440154", "#463480", "#31688E", "#21918C"
GREEN, LIME, BLACK, WHITE = "#22A884", "#68A91B", "#000000", "#FFFFFF"
PALETTE = [PURPLE, INDIGO, BLUE, TEAL, GREEN, LIME, BLACK]
LENGTH = {.1: PURPLE, .2: BLUE, .4: TEAL, .6: LIME}
POWER = {.5: PURPLE, .75: INDIGO, 1: BLACK, 1.5: TEAL, 2: LIME}
PATHS = [.5, 2/3, .8]
WINDOW = {.15: PURPLE, .25: INDIGO, .4: BLUE, .5: TEAL, .75: GREEN, .9: LIME, 1: BLACK,
          .49: INDIGO, .51: GREEN, .6: LIME}
POISSON = {0: BLACK, .2: TEAL, .4: PURPLE}
GRIDS = {32: (PURPLE, "o"), 64: (BLUE, "s"), 128: (TEAL, "^")}
REF = dict(color=BLACK, linewidth=1.25, linestyle="--")
FONT = "Times New Roman"
STYLE = {
    "font.family": "serif", "font.serif": [FONT], "font.size": 13,
    "axes.titlesize": 16, "axes.titleweight": "normal", "axes.labelsize": 15,
    "xtick.labelsize": 13, "ytick.labelsize": 13, "legend.fontsize": 13,
    "figure.facecolor": WHITE, "axes.facecolor": WHITE, "savefig.facecolor": WHITE,
    "text.color": BLACK, "axes.labelcolor": BLACK, "axes.edgecolor": BLACK,
    "axes.linewidth": .9, "xtick.color": BLACK, "ytick.color": BLACK,
    "xtick.direction": "out", "ytick.direction": "out",
    "xtick.major.width": .8, "ytick.major.width": .8,
    "xtick.major.size": 3.5, "ytick.major.size": 3.5, "xtick.top": False, "ytick.right": False,
    "lines.linewidth": 2., "lines.markersize": 5.5, "lines.markerfacecolor": WHITE,
    "lines.markeredgewidth": 1.15, "legend.frameon": False, "legend.handlelength": 1.45,
    "legend.handletextpad": .45, "legend.columnspacing": 1., "legend.labelspacing": .27,
    "mathtext.fontset": "custom", "mathtext.rm": FONT, "mathtext.it": FONT+":italic",
    "mathtext.bf": FONT+":bold", "mathtext.bfit": FONT+":bold:italic",
    "mathtext.cal": FONT+":italic", "mathtext.sf": FONT, "mathtext.tt": FONT,
    "mathtext.fallback": "stix", "text.usetex": False, "axes.grid": False,
    "axes.prop_cycle": mpl.cycler(color=PALETTE), "axes.titlepad": 7, "axes.labelpad": 3,
    "savefig.dpi": 600, "figure.dpi": 600, "svg.fonttype": "path",
    "svg.hashsalt": "lean-pf-1", "savefig.bbox": None, "savefig.transparent": False,
    "axes.spines.left": True, "axes.spines.bottom": True,
    "axes.spines.top": False, "axes.spines.right": False,
}

DAMAGE_CMAP = mpl.colormaps["afmhot"]
ERROR_CMAP = LinearSegmentedColormap.from_list(
    "soft_error",
    [(0.00, "#FFFCF9"), (0.20, "#FCEDE5"), (0.40, "#F5D4C9"),
     (0.60, "#E8B0A5"), (0.80, "#D58B82"), (1.00, "#B95C56")],
    N=256,
)
TRACTION_CMAP = LinearSegmentedColormap.from_list(
    "fracture_traction",
    [(0.00, "#FFF8F0"), (0.25, "#F5C6B5"), (0.50, "#E58A75"),
     (0.75, "#BA3C38"), (1.00, "#710E20")],
    N=256,
)
SIGNED_CMAP = LinearSegmentedColormap.from_list(
    "fracture_signed",
    [(0.00, "#245579"), (0.25, "#9CC4D8"), (0.50, "#FFFFFF"),
     (0.75, "#E7A49A"), (1.00, "#A62532")],
    N=257,
)
assert tuple(SIGNED_CMAP(.5)) == (1., 1., 1., 1.)

SIZES = {"pair": (8, 3.6), "triple": (8.4, 3.6), "errors": (8.2, 3.7),
         "healing": (8.4, 5.4), "quad": (8, 6), "compact": (8, 7.9),
         "full": (8.6, 9), "geometry": (8, 2.8)}
RECORDS = {}
PARSER = MathTextParser("path")


def grid(titles, kind="pair", *, rows=1, left=.81, right=.19, bottom=.99,
         top=.43, gap=.91, vgap=.99, shared=False, equal=False):
    """Fixed margins in inches. Colorbars live in their own columns outside GridSpec."""
    w, h = SIZES[kind]
    cols = len(titles)
    dx = (w-left-right-gap*(cols-1))/cols
    if equal:
        vgap = (h-top-bottom-rows*dx*10/18)/(rows-1)
    dy = (h-top-bottom-vgap*(rows-1))/rows
    fig = plt.figure(figsize=(w, h))
    spec = fig.add_gridspec(rows, cols, left=left/w, right=1-right/w, bottom=bottom/h,
                            top=1-top/h, wspace=gap/dx, hspace=vgap/dy)
    axes = spec.subplots(sharey="row" if shared else False, sharex=equal, squeeze=False)
    for ax, title in zip(axes[0], titles):
        if title:
            ax.set_title(title, y=1.)
    return fig, axes[0] if rows == 1 else axes


def legend(fig, ax=None, *, handles=None, y=.10, **kw):
    if handles is None:
        handles = ax.get_legend_handles_labels()[0]
    fig.legend(handles=handles, loc="lower center", ncols=len(handles),
               bbox_to_anchor=(.5, y/fig.get_figheight()), borderaxespad=0, borderpad=0, **kw)


def line(label, color=BLACK, marker=None, ls="-"):
    return Line2D([], [], color=color, marker=marker, ls=ls, label=label)


def bar(fig, ax, img, label, ticks, **kw):
    rect = ax.get_position()
    w = fig.get_figwidth()
    cax = fig.add_axes([rect.x1+.13/w, rect.y0, .13/w, rect.height])
    cb = fig.colorbar(img, cax=cax, ticks=ticks, **kw)
    cb.outline.set(color=BLACK, linewidth=.9, visible=True)
    cb.set_label(label, labelpad=5)
    cb.ax.yaxis.set_minor_locator(NullLocator())
    cb.ax.tick_params(axis="y", length=3.5, width=.8, color=BLACK)


def mesh_axis(a):
    a.set_xscale("log", base=2)
    a.set_xticks(2**np.array([5, 8, 11, 14, 16]))
    a.xaxis.set_minor_locator(NullLocator())
    a.set_xlabel("Cells per half band, $N$")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def hashes():
    return {str(p.relative_to(DATA)): digest(p) for p in sorted(DATA.rglob("*")) if p.is_file()}


def fonts():
    paths = {}
    for style in ("", ":italic", ":bold", ":bold:italic"):
        path = fm.findfont(FONT+style, fallback_to_default=False)
        if fm.get_font(path).family_name != FONT:
            raise RuntimeError(path)
        paths[style[1:] or "regular"] = Path(path).name
    return paths


def is_map(ax):
    return bool(ax.images) or any(isinstance(obj, (mpl.collections.QuadMesh, ContourSet))
                                  for obj in ax.collections)


def audit(fig, renderer):
    """Inspect final Agg pixels, not layout requests. Coordinates below are in inches."""
    dpi = fig.dpi
    axes = [a for a in fig.axes if a.get_subplotspec() is not None]
    rect = np.array([a.get_window_extent(renderer).bounds for a in axes])/dpi
    # Only the combined plate has rows of intentionally different height.
    err = 0. if getattr(fig, "mixed_heights", False) else max(np.ptp(rect[:,2]),np.ptp(rect[:,3]))
    for i,ax in enumerate(axes):
        for j,other in enumerate(axes[:i]):
            if ax.get_subplotspec().rowspan == other.get_subplotspec().rowspan:
                err = max(err, *abs(rect[i,2:]-rect[j,2:]))
    labels = set()
    math_fonts = set()
    titles = []
    frames = []
    for i, a in enumerate(axes):
        spec = a.get_subplotspec()
        for j, b in enumerate(axes[:i]):
            other = b.get_subplotspec()
            if spec.rowspan == other.rowspan:
                err = max(err, abs(rect[i,1]-rect[j,1]))
                if a.get_title() and b.get_title():
                    err = max(err, abs(a.title.get_transform().transform(a.title.get_position())[1]-
                                       b.title.get_transform().transform(b.title.get_position())[1])/dpi)
            if spec.colspan == other.colspan:
                err = max(err, abs(rect[i,0]-rect[j,0]))
        if a.axison:
            visible = [side for side, spine in a.spines.items() if spine.get_visible()]
            expected = {"left", "bottom", "top", "right"} if is_map(a) else {"left", "bottom"}
            assert set(visible) == expected
            assert all(a.spines[k].get_edgecolor()[:3] == (0,0,0) and
                       a.spines[k].get_linewidth() == .9 for k in visible)
            for axis in (a.xaxis, a.yaxis):
                for tick in axis.get_major_ticks() + axis.get_minor_ticks():
                    assert not tick.tick2line.get_visible()
                    assert tick.get_tickdir() == "out"
                    assert mpl.colors.to_hex(tick.tick1line.get_color()) == "#000000"
            frames.append(visible)
        else:
            frames.append([])
        assert a.get_facecolor() == (1,1,1,1)
        assert all(mpl.colors.to_hex(l.get_color()).upper() in PALETTE+[WHITE] for l in a.lines)
        titles.append(a.get_title())
    scales = []
    for a in fig.axes:
        if a in axes:
            continue
        cb = a._colorbar
        b = cb.mappable.axes
        box = a.get_window_extent(renderer)
        plot = b.get_window_extent(renderer)
        err = max(err, abs(box.y0-plot.y0)/dpi, abs(box.y1-plot.y1)/dpi)
        assert .12 <= box.width/dpi <= .15 and .10 <= (box.x0-plot.x1)/dpi <= .15
        assert cb.outline.get_visible() and cb.outline.get_edgecolor()[:3] == (0,0,0)
        assert cb.outline.get_linewidth() == .9
        scales.append(dict(label=a.get_ylabel(), limits=list(cb.mappable.get_clim()),
                           cmap=cb.cmap.name, norm=type(cb.norm).__name__,
                           bounds_in=(np.array(box.bounds)/dpi).round(6).tolist()))
    for a in axes:
        for obj in a.collections:
            if not isinstance(obj, mpl.collections.QuadMesh):
                continue
            v = obj.get_array()
            lo, hi = obj.get_clim()
            assert np.isfinite(v).all() and lo <= v.min() and hi >= v.max()
            if lo < 0:
                assert obj.cmap is SIGNED_CMAP
                assert lo == -hi and tuple(obj.to_rgba(0.)) == (1.,1.,1.,1.)
            elif isinstance(obj.norm, LogNorm):
                assert obj.cmap is ERROR_CMAP
            elif obj.cmap is DAMAGE_CMAP:
                assert (lo, hi) == (0., 1.)
            else:
                assert obj.cmap is TRACTION_CMAP
    for t in fig.findobj(Text):
        label = t.get_text()
        if not t.get_visible() or not label.strip():
            continue
        # Tick candidates outside the limits are invisible during draw.
        if t.axes is None and t.get_window_extent(renderer).width == 0:
            continue
        prop = t.get_fontproperties()
        family = fm.get_font(fm.findfont(prop, fallback_to_default=False)).family_name
        assert family == FONT, (label, family)
        labels.add(family)
        if "$" in label:
            for part in label.splitlines():
                glyphs = PARSER.parse(part, dpi=72, prop=prop).glyphs
                math_fonts.update(font.family_name for font, *_ in glyphs)
    # get_tightbbox includes rendered tick labels, legends, axis labels and annotations.
    box = fig.get_tightbbox(renderer)
    margins = [box.x0, box.y0, fig.get_figwidth()-box.x1, fig.get_figheight()-box.y1]
    assert min(margins) >= 0, (titles, margins)
    assert err <= .01, (titles, err)
    assert fig._suptitle is None and fig.get_facecolor() == (1,1,1,1)
    assert all(f == FONT or f.startswith("STIX") for f in math_fonts), math_fonts
    return dict(panels=titles, visible_spines=frames, axes_in=rect.round(6).tolist(), alignment_error_in=float(err),
                colorbars=scales, margins_in=np.round(margins, 5).tolist(),
                text_fonts=sorted(labels), math_fonts=sorted(math_fonts))


def finish(fig, name, caption):
    # Classify each data panel after drawing its artists. Colorbars own their outlines.
    for ax in fig.axes:
        if ax.get_subplotspec() is not None and ax.axison and is_map(ax):
            ax.spines[["top", "right"]].set_visible(True)
            for curve in ax.lines:
                if mpl.colors.to_hex(curve.get_color()).upper() == WHITE:
                    curve.set_path_effects([patheffects.withStroke(
                        linewidth=curve.get_linewidth() + .85, foreground=BLACK)])
    fig.canvas.draw()
    check = audit(fig, fig.canvas.get_renderer())
    png = OUT/(PRIMARY.get(name,name)+".png")
    fig.savefig(png, dpi=600)
    # Embed the unchanged mesh at print resolution. Keep axes and overlays as paths.
    for mesh in fig.findobj(mpl.collections.QuadMesh):
        mesh.set_rasterized(True)
    svg = png.with_suffix(".svg")
    fig.savefig(svg, dpi=600, metadata={"Date": None})
    content = svg.read_text()
    assert "DejaVu" not in content and "<text " not in content
    files = [png.name, svg.name]
    RECORDS[name] = dict(files=files, role="main" if name in PRIMARY else "supplement",
                         size_in=fig.get_size_inches().tolist(), caption=caption, **check)
    plt.close(fig)
    print(name, flush=True)


def E01():
    d = np.load(DATA/"E01.npz")
    fig, axes = grid(["Calibrated", r"Fixed $a_0$"], gap=.32, left=.73, right=.27, shared=True)
    # Common material reference, including the rows with uncalibrated strength.
    wc = 2.0
    axes[0].plot(d["w"][0,0]/wc, d["traction"][0,0], color=BLACK)
    for i, b in enumerate(d["b"]):
        for j, a in enumerate(axes):
            a.plot(d["w"][j,i]/wc, d["traction"][j,i], color=LENGTH[b],
                   marker="os^D"[i], markevery=(20+36*i, 162), ls="-" if j else "none",
                   label=fr"$b/\ell_{{\rm ch}}={b:g}$")
            a.set(xlim=(0,1.8), ylim=(0,1.5), xticks=np.arange(0,1.81,.3),
                  yticks=np.arange(0,1.51,.3), xlabel="Opening, $w/w_c$")
    axes[0].set_ylabel(r"Traction, $\sigma/f_t$")
    legend(fig, axes[1])
    finish(fig, "E01_calibration", "All four calibrated responses coincide. Holding a0 at its b/l_ch=0.2 value changes strength but preserves fracture work. Both axes use the same material reference ft=Gf=1, wc=2Gf/ft=2.")

    fig, axes = grid([fr"$d_*={m:g}$" for m in d["m"]], "triple", shared=True, gap=.3)
    for j, a in enumerate(axes):
        for b, u in zip(d["b"], d["damage"][:,j]):
            a.plot(d["x"], u, color=LENGTH[b], label=fr"$b/\ell_{{\rm ch}}={b:g}$")
        a.set(xlim=(-1,1), ylim=(0,1), xticks=[-1,0,1], xlabel=r"Position $x/\ell_{\rm ch}$")
    axes[0].set_ylabel("Damage $d$")
    legend(fig, axes[0])
    finish(fig, "E01_profiles", "Exact one-dimensional damage profiles at three central damage states for the same four material length scales.")

    fig, axes = grid(["Parameter product","Tensile strength"], "quad", rows=2,
                     left=.91, gap=1.03, vgap=1.04, bottom=1.03)
    for i, label in enumerate([r"$b^{-1/2}$", r"$b^{-1}$", r"$b^{-3/2}$", "Decaying", "Persistent"]):
        style = dict(color=[PURPLE,TEAL,LIME,BLUE,BLACK][i], label=label,
                     ls=["-","-","-",":","--"][i])
        for a, k in zip(axes.flat, ("ratio","path_peak","surface_w1")):
            a.plot(d["n"], d[k][i], **style)
            a.set(xlim=(.75,16.25), xticks=[1,4,8,12,16], xlabel="Refinement index $n$")
        for j in ([-2,-1] if i == 4 else [-1]):
            axes[1,1].plot(d["opening"], d["surface"][i,j], **style)
    for a, label in zip(axes[0], [r"$A_b/A_*$", "$f_A/f_t$"]):
        a.set(yscale="log", ylim=(2**-9,2**9), ylabel=label, yticks=[.01,1,100])
    axes[1,0].set(ylabel="$g_A(1)/G_f$", ylim=(-.03,1.05), title="Energy at fixed opening")
    axes[1,1].set(ylabel="$g_A(w)/G_f$", ylim=(-.03,1.05), title="Surface energy",
                  xlim=(0,3), xlabel="Opening $w$")
    legend(fig, axes[0,0])
    finish(fig, "E01_scaling", "Power paths are brittle, cohesive and degenerate in legend order. Oscillations decay or persist. Unit opening is fixed in the lower left. The lower right shows n=16 and both phases n=15,16 of the persistent path. Finite samples illustrate the proved classification.")


def E02():
    d = np.load(DATA/"E02.npz")
    fig, axes = grid(["$p=0.5$","$p=1$","$p=2$"], "healing", rows=2, shared=True,
                     left=.82, right=1.4, gap=.19, vgap=.21, bottom=.69)
    x, m = d["x_b"], d["m"]
    lim = max(.012, math.ceil(abs(d["increment"]).max()*1000)/1000)
    for j, i in enumerate([0,2,4]):
        a, b = axes[:,j]
        u = a.pcolormesh(x, m, d["damage"][i], cmap=DAMAGE_CMAP, vmin=0, vmax=1)
        v = b.pcolormesh(x, (m[1:]+m[:-1])/2, d["increment"][i],
                         cmap=SIGNED_CMAP, vmin=-lim, vmax=lim)
        for sign in (-1,1):
            a.plot(sign*d["width"][i], m, color=WHITE, lw=1.2, ls=(0,(3,3)))
        for ax in (a,b):
            ax.set(xlim=(x.min(),x.max()), ylim=(.02,.98), xticks=[-2,-1,0,1,2],
                   yticks=[.2,.4,.6,.8])
        a.tick_params(labelbottom=False, bottom=False)
        b.set_xlabel("Position $x/b$")
    for a in axes[:,0]:
        a.set_ylabel(r"Central damage $d_*$")
    bar(fig, axes[0,-1], u, "Damage $d$", [0,.25,.5,.75,1])
    bar(fig, axes[1,-1], v, r"Damage increment $\Delta d$", np.linspace(-lim,lim,5))
    finish(fig, "E02_healing", "Dashed curves track the damage band edges. Increments between adjacent central damage levels (step 0.01) are located at midpoints. Blue denotes healing, white denotes zero change and red denotes growth. The p<1 family is a geometric extrapolation.")

    fig, (a,b) = grid(["Damage band width","Maximum damage decrease"], gap=1.16, left=.78, right=.28)
    for i, p in enumerate(d["p"]):
        a.plot(m, d["width"][i], color=POWER[p], label=f"$p={p:g}$")
        b.plot(m[1:], d["healing_max"][i], color=POWER[p], zorder=4 if p==1 else 2)
    for ax in (a,b):
        ax.set(xlabel=r"Central damage $d_*$", xticks=[0,.25,.5,.75,1], xlim=(0,1))
    a.set_ylabel("Half width $B/b$")
    b.set_ylabel(r"$\max_x(-\Delta d)_+$")
    b.set_yticks([0,.005,.010])
    legend(fig, a)
    finish(fig, "E02_width", "B is the half width here. The maximum local decrease is plotted at the end of each step. The three p>=1 curves coincide at zero.")


def log_edges(values):
    centers = np.log(values)
    mid = (centers[1:]+centers[:-1])/2
    return np.exp(np.r_[2*centers[0]-mid[0],mid,2*centers[-1]-mid[-1]])


def E03():
    d, j = np.load(DATA/"E03.npz"), data("E03")
    names = ["Opening error","Gradient error"]
    fig, axes = grid(names, "errors", shared=True, gap=.26, left=.94, right=1.29, bottom=.73)
    H, z = d["H"], d["z"]
    low = min(d["abs0"].min(), d["abs1"].min())
    high = max(d["abs0"].max(), d["abs1"].max())
    norm = LogNorm(10.**min(-12,math.floor(math.log10(low))), 10.**max(5,math.ceil(math.log10(high))))
    for i, a in enumerate(axes):
        a.set_xscale("log")
        a.set_yscale("log")
        img = a.pcolormesh(log_edges(H),log_edges(z),d[f"abs{i}"].T,shading="flat",
                           cmap=ERROR_CMAP,norm=norm, antialiased=False)
        a.plot(H, H**(2/3), ls="--", color=BLACK, lw=1.05, clip_on=True)
        a.set(xlim=(H.min(),H.max()), ylim=(z.min(),z.max()), xlabel="Mesh size $h/b$",
              xticks=[1e-4,1e-3,1e-2,1e-1], yticks=10.**np.arange(-6,0))
        a.xaxis.set_minor_locator(NullLocator())
        a.yaxis.set_minor_locator(NullLocator())
    axes[0].set_ylabel(r"Remaining integrity $z=1-d_*$")
    bar(fig, axes[1], img, "Absolute error", 10.**np.array([-12,-9,-6,-3,0,3,5]),
        format=LogFormatterMathtext())
    finish(fig, "E03_heatmap", "Level A exact compliance of sampled P1 integrity. The 16 by 101 original cells use logarithmic midpoint edges and a common LogNorm without interpolation. The black dashed path z=H^(2/3) is a theoretical scaling path, not a finite mesh boundary.")

    fig, (a,b) = grid(names, left=.91, gap=1.03, bottom=1.05)
    for r, label, c, mark in zip(PATHS, ["1/2","2/3","4/5"], [LIME,TEAL,PURPLE], "os^"):
        q = [v for v in j["paths"] if v["r"] == r]
        for ax, k in [(a,"e0"), (b,"e1")]:
            ax.plot([v["N"] for v in q], [v[k] for v in q], marker=mark,
                    color=c, label=fr"$z=H^{{{label}}}$")
            ax.set_yscale("log")
            mesh_axis(ax)
    a.set_ylabel(r"$|W_N-(1-z)|$")
    b.set_ylabel(r"$|W_N'+1|$")
    b.axhline(.125, zorder=1, **REF)
    b.text(.94, .225, r"$1/8$", ha="right", transform=b.get_yaxis_transform())
    legend(fig, a)
    finish(fig, "E03_paths", "The opening converges on all three paths. The derivative is evaluated at fixed N. Its error tends to zero, 1/8, or infinity in legend order.")

    fig, (a,b) = grid(["Single cell","Material sensitivity"], bottom=1.01, gap=1.08)
    one = j["one_cell"]
    a.plot(one["z"], 1-np.array(one["z"]), color=BLACK, label="Exact")
    a.plot(one["z"], one["W"], "o", markevery=5, color=BLUE, label="$N=1$")
    a.set(xlabel="Integrity $z$", ylabel="Opening $W$", xticks=[0,.2,.4,.6,.8])
    a.legend(loc="upper right")
    for i, (name,c) in enumerate(zip(["Continuum","Small root","Large root"],[BLACK,PURPLE,TEAL])):
        y = [u["continuum_dg"] if i==0 else u["roots"][i-1]["dg"] for u in j["fixed_U"]]
        b.plot([u["N"] for u in j["fixed_U"]], y, color=c, marker=[None,"o","s"][i], label=name)
    mesh_axis(b)
    b.axhline(0, color=BLACK, lw=.9)
    b.set(ylabel=r"$(\partial z/\partial g)_U$", ylim=(-18,36), yticks=[-10,0,10,20,30])
    legend(fig,b)
    finish(fig, "E03_material", "One cell gives the exact integrated opening. On each refined mesh the end displacement is set using z=H^(2/3), then held fixed for material differentiation with lambda=0.95 and g=1.")

    fig, (a,b) = grid(["Stress","Loss per update"], left=1.02, gap=.88)
    for i, row in enumerate(j["model_C"]):
        a.plot(i,row["base"]["s"], "o", color=TEAL)
        for k,c in [("",TEAL),("true_",BLACK)]:
            v = np.array([row[k+"J"],row[k+"J1"]])*1e5
            b.plot([i-.2,i+.2],v,color=c)
            for pos,val,mark in zip([i-.2,i+.2],v,"os"):
                b.plot(pos,val,mark,color=c)
    a.axhline(.11, **REF)
    a.axhline(.1, color=BLACK)
    for ax in (a,b):
        ax.set(xlim=(-.46,2.46), xticks=[0,1,2], xticklabels=["32","64","128"], xlabel="Cells per half band, $N$")
    a.set(ylabel=r"$\sigma/f_t$", ylim=(.098,.116), yticks=[.1,.105,.11,.115])
    b.set(ylabel=r"Loss $J$  ($10^{-5}$)",ylim=(0,7.5))
    legend(fig, handles=[line("Continuum"),line("FEM",TEAL),line("Observed",ls="--"),
                         line("Before",marker="o",ls="none"),line("After",marker="s",ls="none")])
    finish(fig, "E03_inverse", "Both loss changes evaluate the same discrete gradient update. U=0.95, g=1, observation 0.11, step 0.2. At N=32 the observation residual changes sign and the continuum loss rises even as the discrete loss falls.")


def E04():
    d, rows = np.load(DATA/"E04.npz"), data("E04")
    r, s = d["T_pi"], d["s"]
    width = r"Window width $D/(\pi b)$"
    opening = "Opening $w/w_c$"
    fig, (a,b) = grid(["Traction","Surface energy"], left=.71, right=.29, gap=.91)
    for t in [.15,.25,.4,.5,.75,.9,1.]:
        i = np.argmin(abs(r-t))
        for ax, k in [(a,"traction"), (b,"energy")]:
            ax.plot(s, d[k][i], color=WINDOW[t], label=f"{t:g}", ls="--" if t==1 else "-")
            ax.set(xlim=(0,1), xlabel=opening, xticks=[0,.25,.5,.75,1])
        if t < .5:
            a.plot(d["peak_s"][i], d["peak"][i], "o", color=WINDOW[t])
    a.set_ylabel(r"$\sigma/f_A$")
    b.set_ylabel(r"$g_{\mathrm{eff}}(w)/G_f$")
    legend(fig, handles=[line(r"$D/(\pi b)$", ls="none")]+a.get_legend_handles_labels()[0],
           columnspacing=.8, handlelength=1.25)
    finish(fig, "E04_response", "D is the total window width. The limit opening w/wc equals s with wc=2Gf/fA. Circles identify the exact interior peaks. The black dashed line is unconstrained linear softening. Work increases below D=pi b and initial hardening requires D<pi b/2.")

    fig,(a,b) = grid(["Traction","Strength and work"], "errors", gap=1.99, bottom=.7, left=.73, right=.28)
    u = a.pcolormesh(s,r,d["traction"],cmap=TRACTION_CMAP,vmin=0,vmax=3.25,rasterized=True)
    a.plot(d["peak_s"][r<=.5], r[r<=.5],color=WHITE,lw=1.5)
    a.axhline(.5,color=WHITE,ls="--",lw=1.25)
    a.set(xlabel=opening,ylabel=width,xlim=(0,1),ylim=(.1,1),yticks=[.1,.3,.5,.7,.9,1])
    bar(fig,a,u,r"Traction $\sigma/f_A$",[0,1,2,3])
    b.plot(r,d["peak"],color=PURPLE,label=r"$\sigma_{\max}/f_A$")
    b.plot(r,d["work"],color=TEAL,label=r"$G_{\mathrm{eff}}/G_f$")
    b.axvline(.5,**REF)
    b.set(xlabel=width,ylabel="Ratio",xlim=(.1,1),xticks=[.1,.3,.5,.7,1])
    b.legend(loc="upper right",handlelength=1.1)
    finish(fig,"E04_map","The white curve is the locus of peak traction. Dashed lines mark D/(pi b)=0.5. The heatmap uses the 271 by 501 analytical samples. Peak strength and complete fracture work are shown as dimensionless ratios. In the SVG, only the sampled color field and color scale are rasterized.")

    fig, axes = grid([fr"$w/w_c={v:g}$" for v in d["profile_s"]],"triple",shared=True,gap=.23)
    for j,ax in enumerate(axes):
        for t,u in zip(d["profile_T_pi"],d["damage"][:,j]):
            ax.plot(d["x_b"],u,color=WINDOW[t],label=fr"$D/(\pi b)={t:g}$",ls="--" if t==1 else "-")
        ax.set(xlim=(-1.7,1.7),ylim=(0,1),xlabel="Position $x/b$")
    axes[0].set_ylabel("Damage $d$")
    legend(fig,axes[0],columnspacing=.8)
    finish(fig,"E04_profiles","Exact one-dimensional damage profiles at three normalized openings. Colors denote total allowed width relative to the natural damage band.")

    fig,(a,b,c) = grid(["Initial traction","Maximum error","Finite scale"],"triple",
                        left=.82,right=.16,gap=.76,bottom=1.02)
    for t in [.4,.49,.5,.51,.6]:
        i = np.argmin(abs(r-t))
        a.plot(s[:36],d["traction"][i,:36],color=WINDOW[t],label=f"{t:g}")
        q = [u for u in rows["limit"] if u["N"]==128 and u["r"]==t and u["s"]<.071]
        a.plot([u["s"] for u in q],[u["p1_traction"] for u in q],"o",color=WINDOW[t])
    a.set(xlabel=opening, ylabel=r"$\sigma/f_A$",ylim=(.81,1.07),xticks=[0,.03,.06],yticks=[.85,.95,1.05])
    a.legend(title=r"$D/(\pi b)$",loc="lower center",ncols=2,handlelength=.9,
             columnspacing=.65,handletextpad=.3,labelspacing=.11,borderaxespad=0)
    for k,label,color in [("gap","Energy",TEAL),("traction_error","Traction",PURPLE)]:
        errors = [max(abs(u[k]) for u in rows["limit"] if u["N"]==n) for n in GRIDS]
        b.semilogy(list(GRIDS), errors, color=color,label=label)
        for (n, (_, mark)), error in zip(GRIDS.items(),errors):
            b.plot(n,error,marker=mark,ls="none",color=color)
    b.set(xlabel="Cells $N$",xticks=list(GRIDS),ylim=(7e-5,.012))
    for t in [.25,.5,.75]:
        q = [u for u in rows["finite"] if u["N"]==128 and np.isclose(u["T"],np.pi*t)]
        x = [u["end_gap"] for u in q]
        c.plot(x,[u["energy"] for u in q],color=WINDOW[t],label=f"{t:g}")
        c.plot(x,[u["p1"] for u in q],"o",color=WINDOW[t])
    c.set(xlabel=r"End gap $f_A|\Delta u|/(2G_f)$",ylabel="$E/G_f$",xticks=[.15,.5,.85],ylim=(0,2.1))
    c.legend(title=r"$D/(\pi b)$",loc="upper left",handlelength=.8,handletextpad=.3,
             labelspacing=.11,borderaxespad=.1)
    legend(fig,handles=[line("Analytical"),line("P1, $N=128$",marker="o",ls="none"),
                        line("Energy error",TEAL),line("Traction error",PURPLE)])
    finish(fig,"E04_minima","Left and right compare analytical values with P1 minimization at N=128. Center shows maximum absolute errors over all limit trials at each resolution. The finite k=0.95 panel uses the total end displacement difference, not the limit crack opening.")

    fig,axes = grid(["",""],left=.98,gap=1.11)
    for ax, t in zip(axes, [.4, .49]):
        sp = d["peak_s"][np.argmin(abs(r-t))]
        scale = 100 if t == .4 else 10000
        # Parametrize the exact overlay by angle to resolve the shallow peak.
        beta = np.linspace(t*np.pi, np.pi, 20001)
        p = np.sin(beta)/np.sin(t*np.pi)
        ratio = (beta/np.pi-t*p)/sp
        keep = (ratio >= .82) & (ratio <= 1.18)
        ax.plot(ratio[keep], scale*(p[keep]-1), color=BLACK, label="Analytical")
        for n, (color, mark) in GRIDS.items():
            q = [u for u in rows["limit"] if u["r"] == t and u["N"] == n
                 and .82 < u["s"]/sp < 1.18]
            ax.plot([u["s"]/sp for u in q], [scale*(u["p1_traction"]-1) for u in q],
                    mark, color=color, mfc="white", label=f"$N={n}$")
        ax.set(title=fr"$D/(\pi b)={t}$",
               xticks=[.85,1,1.15], xlabel=r"$w/w_{\mathrm{peak}}$", ylabel=fr"$ {scale}\,(\sigma/f_A-1)$")
    legend(fig,axes[0])
    finish(fig,"E04_peaks","The exact angle parametrization gives the reference curve. P1 minima are shown at 0.9, 1 and 1.1 times peak opening on three meshes. The ordinates magnify excess traction by 100 and 10000, respectively.")


def traction_axes(axes, rows, curves, work):
    for i,(curve,case) in enumerate(zip(curves,"ABI")):
        if work:
            x = np.linspace(0,1,201)
            y = curve["q"]*(1-(1-x)**2)
        else:
            x,y = np.array(curve["w_mm"])*1000,curve["T_MPa"]
        color = POISSON[curve["nu"]]
        axes[0].plot(x,y,color=color)
        for j,name in enumerate([case,"ACH"[i]]):
            steps = rows[name+"64"]["steps"]
            x = [v["d0"] if work else v["w_mm"]*1000 for v in steps]
            y = [v["area_G"] if work else v["T_MPa"] for v in steps]
            axes[j].plot(x,y,ls="none",marker="os^"[i],color=color)
            axes[j].set(xlabel=r"Central damage $d_*$" if work else r"Opening $w$ (μm)",
                        xlim=(0,1.02) if work else (0,5.45), ylim=(0,1.06) if work else (0,3.15))
    axes[0].set_ylabel(r"Traction work $W/G_f$" if work else r"Traction $\sigma$ (MPa)")
    return [line(fr"$\nu={nu:g}$",color,"os^"[i],"none")
                         for i,(nu,color) in enumerate(POISSON.items())]+[line("Analytical")]


def side_response(rows, curves, work):
    fig, axes = grid(["Restrained sides","Free sides"],shared=True,gap=.34)
    legend(fig, handles=traction_axes(axes,rows,curves,work))
    finish(fig,"E05_work" if work else "E05_traction",
           ("Cumulative traction work is the oriented integral through the current opening, divided by Gf. " if work
            else "Physical opening subtracts intact compliance at matching reaction and boundary conditions. ")+
           "Solid lines show the restrained analytical law. Open markers show N=64 FEM states through d*=0.8 only. A free zero Poisson control appears on both sides. No FEM path is extrapolated to full separation.")


def scale_bounds(rows, snapshots):
    # Use extrema across both states, including original Gauss values before averaging.
    values = {k:[] for k in ["xx","yy","xy","delta_d"]}
    for (c,m), (_,_,u) in snapshots.items():
        step = next(a for a in rows[c]["steps"] if a["d0"]==m)
        with np.load(DATA/"E05"/step["field"]) as f:
            for k in values:
                values[k].extend((float(u[k].min()),float(u[k].max()),float(f[k].min()),float(f[k].max())))
    units = dict(xx=.25,yy=.05,xy=.025,delta_d=.01)
    limits = {"d":(0.,1.)}
    for k,v in values.items():
        hi = round(math.ceil(max(map(abs,v))/units[k])*units[k],6)
        limits[k] = (0. if k=="xx" and min(v)>=0 else -hi,hi)
    return limits, {k:[min(v),max(v)] for k,v in values.items()}


def plate(snapshots, limits, phase, compact=False):
    cases = ["B64","C64"] if compact else ["B64","C64","H64"]
    keys = ["d","yy","xy","delta_d"] if compact else ["d","xx","yy","xy","delta_d"]
    names = [r"Restrained, $\nu=0.2$", r"Free, $\nu=0.2$", r"Free, $\nu=0.4$"]
    labels = {"d":"Damage $d$", "xx":r"$\sigma_{xx}$ (MPa)", "yy":r"$\sigma_{yy}$ (MPa)",
              "xy":r"$\sigma_{xy}$ (MPa)", "delta_d":r"$d_{\mathrm{FEM}}-d_{\mathrm{1D}}$"}
    if compact:
        for k,title in zip(keys[1:],["Transverse stress","Shear stress","Damage difference"]):
            labels[k] = title+"\n"+labels[k]
    fig, axes = grid(names[:len(cases)],"compact" if compact else "full",rows=len(keys),
                     shared=True,equal=True,gap=.21,top=.44,bottom=.68,
                     left=.68,right=1.55 if compact else 1.29)
    for i,k in enumerate(keys):
        lo,hi = limits[k]
        # Nonnegative axial stress uses the same palette as traction, in MPa.
        cmap = SIGNED_CMAP if lo < 0 else (DAMAGE_CMAP if k == "d" else TRACTION_CMAP)
        norm = Normalize(lo,hi)
        for j,case in enumerate(cases):
            x,y,u = snapshots[case,phase]
            a = axes[i,j]
            image = a.pcolormesh(x,y,u[k],shading="auto",cmap=cmap,norm=norm)
            a.set(xlim=(-9,9),ylim=(-5,5),aspect="equal",xticks=[-8,-4,0,4,8],yticks=[-4,0,4])
            a.tick_params(bottom=i==len(keys)-1,left=j==0)
            if j==0:
                a.set_ylabel("$y$ (mm)")
            if i==len(keys)-1:
                a.set_xlabel("$x$ (mm)")
        ticks = [lo,0,hi] if lo<0 else ([0,.5,1] if k=="d" else [0,1,2])
        bar(fig,axes[i,-1],image,labels[k],ticks)
    finish(fig,"E05_fields" if compact else f"E05_fields_{int(100*phase)}",
           f"Plane stress at d*={phase:g}, b=5 mm, full height=10 mm, N=64. Columns correspond to "+
           ", ".join(cases)+". The central view spans 18 by 10 mm at physical aspect. Damage and damage difference are nodal. Nominal stresses are element averages weighted by the nine Gauss weights. All plates share the same limits. The difference uses the one-dimensional band at matching central damage.")


def profiles(rows,snapshots):
    fig, axes = grid([r"$d_*=0.5$",r"$d_*=0.8$","Transverse range"],"triple",
                     bottom=1.25,gap=.62,left=.74,right=.18)
    for j,m in enumerate([.5,.8]):
        x,y,u = snapshots["C64",m]
        a = axes[j]
        for idx,color in zip([len(y)//2,3*len(y)//4,len(y)-1],[PURPLE,BLUE,TEAL]):
            a.plot(x,u["d"][idx],label=f"$y={y[idx]:g}$ mm" if idx!=3*len(y)//4 else
                   f"$y={y[idx]:.2f}$ mm",color=color)
        a.plot(x,(u["d"]-u["delta_d"])[0],color=BLACK,ls="--",label="1D")
        a.set(xlim=(-8,8),ylim=(0,1),xlabel="$x$ (mm)",xticks=[-8,-4,0,4,8])
    axes[0].set_ylabel("Damage $d$")
    axes[1].tick_params(left=False,labelleft=False)
    a = axes[2]
    for m,color in zip([.5,.8],[BLUE,PURPLE]):
        for cases,mark in [("ECF","o"),("DG","^")]:
            for n in (32,64):
                q = [rows[c+str(n)] for c in cases]
                a.plot([v["H_b"] for v in q],
                       [next(step["transverse_d"] for step in v["steps"] if step["d0"]==m) for v in q],
                       marker=mark,color=color,ls="none",ms=4 if n==64 else 8,mfc="none")
    a.set(xlabel="$H_y/b$",yticks=[0,.03,.06],xticks=[1,2,4],xlim=(.67,4.33),ylim=(0,.075))
    legend(fig,axes[0],y=.47)
    legend(fig,handles=[line("$d_*=0.5$",BLUE),line("$d_*=0.8$",PURPLE),
                        line("$b=5$ mm",marker="o",ls="none"),line("$b=10$ mm",marker="^",ls="none")])
    finish(fig,"E05_profiles","Free sides at nu=0.2. The left panels sample case C at three nodal heights (N=64). The right panel shows the maximum transverse range for E,C,F and D,G. Larger hollow markers are N=32, smaller are N=64. The two legend rows apply to profiles and ranges respectively.")


def geometry():
    fig, axes = grid([""],"geometry",rows=2,top=.06,bottom=.06,vgap=.1,left=.08,right=.08)
    titles = [r"Free sides    $\sigma_{yy}=\sigma_{xy}=0$",
              r"Restrained sides    $u_y=0,\ \sigma_{xy}=0$"]
    for j,a in enumerate(axes[:,0]):
        a.set(xlim=(-140,140),ylim=(-22,22),aspect="equal")
        a.axis("off")
        a.add_patch(Rectangle((-100,-5),200,10,ec=BLACK,fc=WHITE,lw=.9))
        a.add_patch(Rectangle((-9,-5),18,10,ec=TEAL,fc="none",lw=1.4))
        a.text(0,15.5,titles[j],ha="center",va="center",fontsize=16)
        a.text(-119,0,r"$u_x=0$",ha="center",va="center",fontsize=15)
        a.text(120,0,r"$u_x=\Delta$",ha="center",va="center",fontsize=15)
        if j:
            for side in (-1,1):
                for x in np.linspace(-94,94,15):
                    a.add_patch(Circle((x,side*6.6),1.6,edgecolor=BLACK,facecolor=WHITE,lw=.9))
                a.plot([-99,99],[side*8.3]*2,color=BLACK,lw=.9)
        if not j:
            for side in (-1,1):
                a.plot([9*side,9*side],[-6,-10],color=TEAL,lw=.9)
            a.text(0,-15,"18 mm",ha="center",va="center")
            a.text(-67,-15,"$2L=200$ mm",ha="center",va="center")
            a.text(67,-15,"$H_y=10$ mm",ha="center",va="center")
        else:
            for side in (-1,1):
                a.text(100*side,-15,r"$d=0$",ha="center",va="center")
    finish(fig,"E05_geometry","Full 200 mm by 10 mm strip with sliding end grips, d=0 at both ends and prescribed axial displacement difference. The outlined central region is 18 mm wide. Top and bottom rollers impose transverse restraint while permitting axial slip.")


def combined(rows, snapshots, limits):
    """Compare matched half-band resolution and central damage in the same physical window."""
    fig = plt.figure(figsize=(8.6,9.0))
    fig.mixed_heights = True
    space = fig.add_gridspec(4,2,left=.116,right=.854,top=.94,bottom=.116,
                             wspace=.13, hspace=.31, height_ratios=[.46,1,1,1.09])
    axes = space.subplots(squeeze=False)
    for i,title in enumerate(("Restrained sides","Free sides")):
        a = axes[0,i]
        a.set(xlim=(-133,133), ylim=(-33,33))
        a.axis("off")
        a.set_title(title, y=1.)
        a.add_patch(Rectangle((-100,-9),200,18,ec=BLACK,fc=WHITE,lw=.95))
        a.add_patch(Rectangle((-9,-9),18,18,ec=TEAL,fc="none",lw=1.1))
        a.text(-118,0,"←",ha="center",va="center",fontsize=18)
        a.text(118,0,"→",ha="center",va="center",fontsize=18)
        if i==0:
            for side in (-1,1):
                for x in np.linspace(-94,94,12):
                    a.add_patch(Circle((x,side*12),3,ec=BLACK,fc=WHITE,lw=.8))
                a.plot([-100,100],[side*15]*2,color=BLACK,lw=.9)
        a.text(0,-27,r"$u_y=0,\ \sigma_{xy}=0$" if not i else
               r"$\sigma_{yy}=\sigma_{xy}=0$",ha="center",va="center",fontsize=13)
    for row,key,label in [(1,"xy",r"$\sigma_{xy}$ (MPa)"),
                          (2,"delta_d",r"$d_{\mathrm{FEM}}-d_{\mathrm{1D}}$")]:
        lo,hi=limits[key]
        for col,case in enumerate(("B64","C64")):
            a=axes[row,col]
            x,y,u=snapshots[case,.8]
            image=a.pcolormesh(x,y,u[key],shading="auto",cmap=SIGNED_CMAP,
                               norm=Normalize(lo,hi))
            a.set(xlim=(-9,9),ylim=(-5,5),aspect="equal",
                  xticks=[-8,-4,0,4,8],yticks=[-4,0,4])
            a.tick_params(bottom=row==2,labelbottom=row==2,left=not col,labelleft=not col)
            if not col:
                a.set_ylabel("$y$ (mm)")
            if row==2:
                a.set_xlabel("$x$ (mm)")
        bar(fig,axes[row,1],image,label,[lo,0,hi])
    handles=traction_axes(axes[3],rows,data("E05/analytical"),False)
    for col,a in enumerate(axes[3]):
        a.set_xticks(range(6))
        a.tick_params(left=not col,labelleft=not col)
        pos=a.get_position()
        a.set_position([pos.x0,pos.y0,pos.width,pos.height-.037])
    for i,tag in enumerate("abcd"):
        fig.text(.012,axes[i,0].get_position().y1,"("+tag+")",fontsize=15,va="top")
    legend(fig,handles=handles,y=.07)
    finish(fig,"E05_combined","(a) Lateral constraints, schematic. (b) Nominal shear stress, "
           "nine-point quadrature weighted cell means. (c) Nodal damage relative to the matched "
           "one-dimensional band. B64 and C64 at central damage 0.8, Poisson ratio 0.2, b=5 mm, "
           "height 10 mm. (d) Restrained analytical laws and N=64 equilibria to central damage "
           "0.8. The zero-Poisson free control appears in both columns.")


def E05():
    rows = {c+str(n):data(f"E05/{c}{n}") for c in "ABCDEFGHI" for n in [32,64]}
    for work in (False,True):
        side_response(rows,data("E05/analytical"),work)
    snapshots = {(c,m):fields(rows[c],m) for c in ["B64","C64","H64"] for m in [.5,.8]}
    limits,extrema = scale_bounds(rows,snapshots)
    combined(rows, snapshots, limits)
    plate(snapshots,limits,.8,compact=True)
    for phase in (.5,.8):
        plate(snapshots,limits,phase)
    profiles(rows,snapshots)
    geometry()
    return dict(limits=limits,extrema=extrema)


def contact_sheet():
    groups = [
        ["E01_calibration","E01_profiles","E01_scaling"],
        ["E02_healing","E02_width","E03_heatmap"],
        ["E03_paths","E03_material","E03_inverse"],
        ["E04_response","E04_map","E04_profiles"],
        ["E04_minima","E04_peaks","E05_geometry"],
        ["E05_fields","E05_fields_50","E05_fields_80"],
        ["E05_traction","E05_work","E05_profiles"],
        ["E05_combined"],
    ]
    assert sorted(sum(groups,[])) == sorted(RECORDS)
    font = ImageFont.truetype(fm.findfont(FONT,fallback_to_default=False),26)
    heights = [round(780*max(RECORDS[k]["size_in"][1]/RECORDS[k]["size_in"][0] for k in row))+85
               for row in groups]
    sheet = Image.new("RGB",(2460,sum(heights)),WHITE)
    draw = ImageDraw.Draw(sheet)
    y = 0
    for row,h in zip(groups,heights):
        for i,name in enumerate(row):
            with Image.open(OUT/(PRIMARY.get(name,name)+".png")) as im:
                assert im.size == tuple(round(u*600) for u in RECORDS[name]["size_in"])
                assert abs(im.info["dpi"][0]-600)<1
                assert im.getpixel((0,0))[:3]==(255,255,255)
                im.thumbnail((780,h-77),Image.Resampling.LANCZOS)
                center = 410+820*i
                draw.text((center,y+28),name,font=font,anchor="mm",fill=BLACK)
                sheet.paste(im,(center-im.width//2,y+50+(h-77-im.height)//2))
        y += h
    sheet.save(OUT/"contact_sheet.png")


def render(folder, groups, font):
    global DATA, FONT
    DATA, FONT = folder, font
    RECORDS.clear()
    OUT.mkdir(parents=True,exist_ok=True)
    # Users can point to a system or application font directory without copying files.
    if os.getenv("LEANPF_FONTS"):
        for file in Path(os.environ["LEANPF_FONTS"]).glob("*.ttf"):
            fm.fontManager.addfont(file)
    try:
        installed = fonts()
    except (ValueError, RuntimeError) as exc:
        raise SystemExit(f"Install the four {FONT} faces or set LEANPF_FONTS to their directory. "
                         "For a compatible redraw, use --font 'Liberation Serif'.") from exc
    style = {k:(v.replace("Times New Roman",FONT) if isinstance(v,str) else v)
             for k,v in STYLE.items()}
    style["font.serif"]=[FONT]
    before = hashes()
    with mpl.rc_context(style):
        for key in groups:
            print("Rendering", key, flush=True)
            globals()[key]()
        if len(groups)==5:
            contact_sheet()
    if hashes()!=before:
        raise RuntimeError("Scientific inputs changed during rendering")
    summary=dict(dpi=600, font_files=installed, matplotlib=mpl.__version__,
                 input_sha256=before, figures=RECORDS, license="CC BY 4.0, Dazhi Zhao")
    (OUT/"figure_manifest.json").write_text(json.dumps(summary,indent=2,allow_nan=False)+"\n")
    print("Rendered",len(RECORDS),"figures in", OUT)
