# Formalizing Length-Scale Insensitivity in Phase-Field Fracture

We formalize Wu and Nguyen's (2018) theory of length scale insensitivity in phase-field fracture using Lean 4 and uncover several interesting insights along the way.

<p align="center">
  <img src="assets/dendrite.png" width="680" alt="Proof atlas of Lean-PF">
</p>

*The proof atlas. Branches represent module imports, and terminal nodes represent mathematical declarations. The visualization is adapted from the [formalization of multiscale fracture](https://github.com/lamm-mit/multiscale-fracture-lean) by Markus J. Buehler.*

<!-- Interactive proof explorer: reserved for a future release. -->

## Length scale insensitivity

[Wu and Nguyen (2018)](https://doi.org/10.1016/j.jmps.2018.06.006) developed a phase-field model that reproduces cohesive fracture independently of the regularization length. We formalize its analytical foundation for a single damage band in a one-dimensional bar with associated linear softening.

Let $d\in[0,1]$ denote damage, $b$ the phase-field length scale, and $a_0$ a positive parameter. The geometric and degradation functions are

$$
\alpha(d)=2d-d^2,
\qquad
\omega(d)=
\frac{(1-d)^2}{(1-d)^2+a_0\alpha(d)}.
$$

For fixed material properties, the entire traction and opening relation depends on $b$ and $a_0$ through their product. Matching the prescribed tensile strength $f_t$ and fracture energy $G_f$ requires

$$
ba_0=\frac{2E_0G_f}{\pi f_t^2},
$$

where $E_0$ is Young's modulus. The resulting cohesive law is

$$
\sigma(w)=f_t\left(1-\frac{w}{w_c}\right),
\qquad
w_c=\frac{2G_f}{f_t},
$$

for $0\leq w\leq w_c$, where $w$ denotes the crack opening and the endpoints are understood by continuity.

![Length scale insensitivity](assets/figures/scaling.png)

*The cohesive response remains unchanged under the prescribed scaling, while the spatial damage profile depends on the regularization length.*

## 1. Forward convergence does not guarantee gradient convergence

Length scale insensitivity is a property of the continuum model. How accurately can its derivatives be recovered from a discrete representation near complete fracture?

Let $z=1-d_*$ denote the remaining integrity at the crack center and $H=h/b$ the normalized mesh size. Consider a uniform mesh with $N$ elements over the half band, so $H=\pi/(2N)$. The normalized opening is $W(z)=1-z$, and $W_N(z)$ is its reconstruction from piecewise linear interpolation of the analytical profile at the prescribed continuum stress, with exact compliance integration.

As $N\to\infty$ and $z\to0^+$, we obtain

$$
\begin{aligned}
W_N\to1
&\iff \frac{H}{z}\to0,\\[6pt]
(W_N,W_N')\to(1,-1)
&\iff \frac{H}{z^{3/2}}\to0.
\end{aligned}
$$

Here the derivative is taken with respect to $z$ at fixed mesh size. In the resolved regime $H/z\to0$, the leading errors are

$$
W_N-W\sim-\frac{H^2}{16z^2},
\qquad
W_N'-W'\sim\frac{H^2}{8z^3}.
$$

![Forward and gradient convergence](assets/figures/gradients.png)

*Along three refinement paths, the opening error vanishes while the gradient error can vanish, approach a positive constant, or diverge.*

This distinction has consequences for inverse problems. In separate numerical experiments with a coupled finite element model, a discrete gradient can reduce the discrete objective while increasing its continuum counterpart.

Related questions concerning the convergence of sensitivity approximations have been studied by [Giles and Ulbrich (2010)](https://doi.org/10.1137/080727464). Crack opening reconstruction in phase-field fracture is discussed by [Yoshioka et al. (2020)](https://doi.org/10.1016/j.cma.2020.113210).

## 2. Confinement can turn softening into hardening

A complete damage band in the original model has a natural width of $\pi b$. What happens when damage is confined to a smaller region?

Let $D$ denote the total width of a window with intact boundaries and define

$$
r=\frac{D}{\pi b}.
$$

Under the prescribed strength calibration, the limiting cohesive response exhibits three regimes:

$$
\begin{cases}
r\geq1,
&\text{Linear softening},\\[4pt]
\frac12\leq r<1,
&\text{Softening with increased fracture work},\\[4pt]
0<r<\frac12,
&\text{Hardening followed by softening}.
\end{cases}
$$

The peak traction satisfies

$$
\frac{\sigma_{\max}}{f_t}=
\begin{cases}
\displaystyle\frac{1}{\sin(\pi r)},
&0<r<\frac12,\\[6pt]
1,&r\geq\frac12,
\end{cases}
$$

and the total cohesive work is

$$
\frac{G_{\mathrm{eff}}}{G_f}=
\begin{cases}
\displaystyle r+\frac{2}{\pi}
\cot\left(\frac{\pi r}{2}\right),
&0<r<1,\\[8pt]
1,&r\geq1.
\end{cases}
$$

![Hardening under spatial confinement](assets/figures/confinement.png)

*Spatial confinement increases the work of separation. Below half the natural band width, the response also develops an initial hardening branch.*

At $r=1/4$, the effective peak traction increases by approximately 41%, and the work of separation increases by approximately 79%, while the material parameters remain unchanged.

A related interaction between interface width and fracture regularization was studied by [Hansen-Dörr et al. (2019)](https://doi.org/10.1016/j.cma.2018.11.020).

## 3. From one to two dimensions

The analytical cohesive law is derived in one dimension. Its extension to two dimensions introduces transverse deformation and additional compatibility conditions.

For a laterally restrained strip containing the full band under plane stress, the original hybrid Rankine formulation admits an analytical solution with the same damage profile. However, its crack opening is modified by Poisson's ratio $0\leq\nu<1/2$:

$$
w_{\mathrm{2D}}=(1-\nu^2)w_{\mathrm{1D}}.
$$

Consequently,

$$
\sigma_{\mathrm{2D}}(w)=
f_t\left(1-\frac{w}{(1-\nu^2)w_c}\right)
$$

up to complete separation, and the effective cohesive work becomes

$$
G_{\mathrm{eff}}=(1-\nu^2)G_f.
$$

The prescribed fracture energy is recovered in this solution class when $\nu=0$.

For traction-free lateral boundaries and nonzero Poisson's ratio, we establish a compatibility obstruction: under the regularity and active damage assumptions of the formalized theorem, the original one-dimensional damage profile cannot be lifted unchanged to a solution of the full two-dimensional equations.

![Fracture in two dimensions](assets/figures/plane-stress.png)

*Transverse deformation changes both the local fields and the cohesive response. At $\nu=0.2$ and $d_*=0.8$, the finite element fields show shear stress and deviations from the one-dimensional damage profile. The traction markers follow equilibria up to $d_*=0.8$.*

The result complements the numerical observations of [Khayaz et al. (2025)](https://doi.org/10.1016/j.engfracmech.2025.111679) concerning fracture toughness in hybrid phase-field formulations.

## Additional insights

Several other mathematical properties emerge from the formalization.

**Damage irreversibility.** Under a common inverse profile law with ordered peak damage and loading coefficients at a fixed crack center, a nondecreasing band width is equivalent to pointwise damage irreversibility. For the power family associated with [Wu (2024)](https://doi.org/10.1016/j.jmps.2024.105841), this property holds precisely when $p\geq1$, where $p$ is the traction order parameter. The geometric extension to $0<p<1$ produces shrinking bands.

**Scaling and relaxation.** Let $A_b=ba_0(b)$. In the one-dimensional scalar variational model, the $\Gamma$-limit as $b\to0$ in the product $L^1$ topology for displacement and integrity depends on the parameter scaling:

$$
\begin{cases}
A_b\to0,
&\text{Griffith fracture},\\[4pt]
A_b\to A\in(0,\infty),
&\text{Cohesive fracture},\\[4pt]
A_b\to\infty,
&\text{Zero energy for intact limiting integrity}.
\end{cases}
$$

Nonconvergent parameter scaling prevents a unique $\Gamma$ limit. We also formalize the relaxation of the corresponding sharp cohesive energy. Related foundations are developed by [Conti et al. (2016)](https://doi.org/10.1016/j.anihpc.2015.02.001) and [Alessi et al. (2026)](https://doi.org/10.1137/25M1759781).

**Global stability.** For a bar with intact ends under prescribed displacement, the partially damaged analytical solution on the corresponding equilibrium branch is a global energy minimizer when the complete band fits inside the bar and

$$
L\leq\ell_{\mathrm{ch}},
\qquad
\ell_{\mathrm{ch}}=\frac{E_0G_f}{f_t^2},
$$

where $L$ denotes the half length of the bar and $\ell_{\mathrm{ch}}$ is the characteristic material length.

**Exact reconstruction on a single element.** The reconstruction has an exceptional case when one element spans the entire half band:

$$
W_1(z)=1-z,
\qquad W_1'(z)=-1.
$$

Both the opening and its derivative are exact on this grid for $z>0$.

## Formalization and reproduction

The linked theorems are formalized in Lean 4 with Mathlib. The project includes the proofs, independent numerical experiments, and scripts for reproducing the figures.

All project modules pass independent kernel replay. The proofs rely only on the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.

The source files and mathematical statements can be explored through the links below.

| Result | Lean source |
|---|---|
| Length scale insensitivity | [Scale.lean](LeanPF/Wu2018/Scale.lean#L49) |
| Damage irreversibility | [Ordering.lean](LeanPF/PhaseField/Ordering.lean#L31) / [PowerThreshold.lean](LeanPF/PhaseField/PowerThreshold.lean#L89) |
| Forward and joint gradient convergence | [Resolution.lean](LeanPF/Wu2018/Resolution.lean#L159) / [Joint.lean](LeanPF/Wu2018/Joint.lean#L86) |
| Exact single element reconstruction | [OneCell.lean](LeanPF/Wu2018/OneCell.lean#L19) |
| Confinement and cohesive response | [WindowLaw.lean](LeanPF/Gamma/WindowLaw.lean#L166) / [WindowFull.lean](LeanPF/Gamma/WindowFull.lean#L215) |
| Plane stress cohesive consistency | [Equivalence.lean](LeanPF/PlaneStress/Equivalence.lean#L108) |
| Free boundary compatibility | [Obstruction.lean](LeanPF/PlaneStress/Obstruction.lean#L75) / [FreeBoundaryRigidity.lean](LeanPF/PlaneStress/FreeBoundaryRigidity.lean#L98) |
| Scaling and relaxation | [Classification.lean](LeanPF/Gamma/Classification.lean#L47) / [Relaxation.lean](LeanPF/Gamma/Relaxation.lean#L47) |
| Global stability | [Lower bound](LeanPF/Wu2018/Global.lean#L293) / [Attainment](LeanPF/Wu2018/Global.lean#L333) |

Install [elan](https://lean-lang.org/install/manual/) and [uv](https://docs.astral.sh/uv/). Run the following commands from the repository root. Lean and Mathlib are pinned to 4.36.0.

```bash
bash scripts/cache.sh
lake build
bash scripts/check.sh
```

The quick check verifies coverage, axioms and the [declaration graph](verification/proof_graph.json). The [result index](verification/formalization.json) distinguishes formal proofs from analytical and numerical evidence.

For full verification, place `Lean-PF-data-v1.0.0.zip` beside the repository directory. The installer also accepts an HTTPS download URL. It checks all 71 files against the [data manifest](experiments/release_atlas/manifest.json).

```bash
uv sync --locked
uv run --locked python -m experiments.release_atlas.data ../Lean-PF-data-v1.0.0.zip
bash scripts/check_all.sh
uv run --locked python -m experiments.release_atlas.run --plot-only
```

Full verification replays the kernel, runs symbolic and numerical tests, and reassembles archived finite element states. To recompute all five experiments and plot the new results with numerical tolerance checks, run

```bash
uv run --locked python -m experiments.release_atlas.run --compute-only
uv run --locked python -m experiments.release_atlas.run --plot-only --source recomputed
```

Append an experiment code (`E01` through `E05`) to select one group. The figures in `output/figures/` use Times New Roman. For a compatible redraw, install Liberation Serif and add `--font "Liberation Serif"`. Set `LEANPF_FONTS` to a directory of locally installed TTFs if needed.

To regenerate the [static proof atlases](visualization/README.md), install Liberation Sans and run `bash visualization/build.sh`.

## Citation and license

If you use this project in your research, please cite it using [CITATION.cff](CITATION.cff).

The source code is released under the [Apache License 2.0](LICENSE). Original scientific figures and numerical data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [asset credits](assets/NOTICE) and [third-party notices](visualization/NOTICE).
