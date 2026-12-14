# Formalizing Length-Scale Insensitivity in Phase-Field Fracture

We formalize Wu and Nguyen's (2018) theory of length scale insensitivity in phase-field fracture using Lean 4 and uncover several interesting insights along the way.

<p align="center">
  <img src="assets/dendrite.png" width="680" alt="Proof atlas of Lean-PF">
</p>

*Proof atlas. Branches represent module imports, and terminal nodes represent mathematical declarations. We adapted the visualization from Markus J. Buehler’s [formalization of multiscale fracture](https://github.com/lamm-mit/multiscale-fracture-lean).*

<!-- Interactive proof explorer: reserved for a future release. -->

## Length scale insensitivity

[Wu and Nguyen (2018)](https://doi.org/10.1016/j.jmps.2018.06.006) developed a phase-field model for cohesive fracture with a traction–opening law independent of the regularization length. We consider its associated linear softening formulation for a single damage band in a one-dimensional bar.

Let $d\in[0,1]$ denote damage, $b>0$ the regularization length, and $a_0>0$ the degradation parameter. The geometric and degradation functions are

$$
\alpha(d)=2d-d^2,
\qquad
\omega(d)=\frac{(1-d)^2}{(1-d)^2+a_0\alpha(d)}.
$$

Fix Young's modulus $E_0$ and the fracture energy $G_f$. Two parameter pairs give the same traction–opening law if and only if they have the same product $ba_0$. Matching the prescribed tensile strength $f_t$ requires

$$
ba_0=\frac{2E_0G_f}{\pi f_t^2}.
$$

The traction $\sigma$ then decreases linearly with crack opening $w$. The cohesive law and the critical opening $w_c$ are

$$
\sigma(w)=f_t\left(1-\frac{w}{w_c}\right),
\qquad
w_c=\frac{2G_f}{f_t},
\qquad 0\leq w\leq w_c,
$$

where the endpoint values follow by continuity.

![Length scale insensitivity](assets/figures/scaling.png)

*Keeping $ba_0$ constant preserves the entire traction–opening curve. Holding $a_0$ fixed instead changes the peak traction and critical opening but preserves the area under the curve.*

## When discrete gradients disagree with continuum material sensitivities

The continuum law gives the opening directly. In a phase-field simulation, we often reconstruct it from the damage profile (see [Yoshioka et al. (2020)](https://doi.org/10.1016/j.cma.2020.113210)). Near complete fracture, how fine must the mesh be to recover both the opening and its derivative?

Let $z=1-d_*$ denote the remaining integrity at the band center, where $d_*$ is the central damage. The corresponding normalized opening is $W(z)=w/w_c=1-z$. Dividing the half band into $N$ uniform elements of length $h$ gives a normalized mesh size $H=h/b=\pi/(2N)$. We reconstruct $W_N(z)$ at the prescribed continuum stress by integrating the compliance of the piecewise linear integrity interpolant exactly.

Primes denote derivatives with respect to $z$ at fixed $N$. As $N\to\infty$ and $z\to0^+$, we obtain

$$
\begin{aligned}
W_N\to1
&\iff \frac{H}{z}\to0,\\[6pt]
(W_N,W_N')\to(1,-1)
&\iff \frac{H}{z^{3/2}}\to0.
\end{aligned}
$$

Resolving the derivative therefore requires a finer mesh near complete fracture. In the regime $H/z\to0$, the leading errors satisfy

$$
W_N-W\sim-\frac{H^2}{16z^2},
\qquad
W_N'-W'\sim\frac{H^2}{8z^3}.
$$

The derivative error carries an extra factor of $1/z$. Along the critical path $z=H^{2/3}$, the opening error vanishes while the slope error tends to $1/8$.

![Forward and gradient convergence](assets/figures/gradients.png)

*The opening converges along all three refinement paths. The absolute error in its derivative tends to zero, approaches $1/8$, or diverges.*

This slope error can reverse the sign of a material sensitivity. Let $g=G_f/G_0$ and $s=\sigma/f_t$ denote the normalized fracture energy and stress, respectively, with $G_0$ a reference fracture energy. For a bar of half-length $L$, take $Lf_t^2/(E_0G_0)=0.95$. On each mesh, we choose the end displacement so that the smaller reconstructed root is $z=H^{2/3}$ at $g=1$. We hold this displacement fixed during differentiation. Although both stresses converge to zero, their [material sensitivities](LeanPF/Wu2018/Recovery.lean) satisfy

$$
\frac{\partial s_{\mathrm{continuum}}}{\partial g}\to20,
\qquad
\frac{\partial s_{\mathrm{discrete}}}{\partial g}\to-\frac{40}{3}.
$$

[Forward and reverse automatic differentiation](experiments/ad.json), implicit differentiation, discrete adjoints, and [finite differences](experiments/layer.json) agree on the negative discrete sensitivity. [Giles and Ulbrich (2010)](https://doi.org/10.1137/080727464) studied a related question about the convergence of sensitivity approximations.

A [separate experiment with coupled displacement and damage finite elements](experiments/coupled.json) reveals another mechanism. The discrete and continuum stress sensitivities have the same sign, while the stress residuals have opposite signs. A single step along the discrete descent direction reduces the discrete objective by 68% and increases its continuum counterpart by 36%.

## Spatial confinement turns softening into hardening

The unconfined band has a natural width of $\pi b$. Suppose damage is confined to a window of total width $D$ with intact boundaries. With the original strength calibration, the width ratio $r=D/(\pi b)$ determines which of three limiting responses occurs.

$$
\begin{cases}
r\geq1,
&\text{Linear softening},\\[4pt]
\frac12\leq r<1,
&\text{Softening with increased work of separation},\\[4pt]
0<r<\frac12,
&\text{Hardening followed by softening}.
\end{cases}
$$

The peak traction $\sigma_{\max}$ exceeds $f_t$ only below the half-width threshold and satisfies

$$
\frac{\sigma_{\max}}{f_t}=
\begin{cases}
\displaystyle\frac{1}{\sin(\pi r)},
&0<r<\frac12,\\[6pt]
1,&r\geq\frac12.
\end{cases}
$$

The work of separation $G_{\mathrm{eff}}$ increases as soon as the full band no longer fits. Integrating the limiting traction–opening law gives

$$
\frac{G_{\mathrm{eff}}}{G_f}=
\begin{cases}
\displaystyle r+\frac{2}{\pi}
\cot\left(\frac{\pi r}{2}\right),
&0<r<1,\\[8pt]
1,&r\geq1.
\end{cases}
$$

[Hansen-Dörr et al. (2019)](https://doi.org/10.1016/j.cma.2018.11.020) studied a related interaction between interface width and fracture regularization.

![Hardening under spatial confinement](assets/figures/confinement.png)

*For $1/2\leq r<1$, the area under the curve increases even though the peak traction remains $f_t$. Below $r=1/2$, traction initially rises with opening.*

## The role of transverse deformation in cohesive fracture

Even when the full damage band fits inside a strip, the lateral boundary conditions affect its cohesive response. Consider a strip under plane stress with its sides restrained against transverse displacement. The hybrid Rankine formulation of Wu and Nguyen then admits an analytical solution with the one-dimensional damage profile. At the same central damage, the opening depends on Poisson's ratio $\nu$ through

$$
w_{\mathrm{2D}}=(1-\nu^2)w_{\mathrm{1D}},
\qquad 0\leq\nu<\frac12.
$$

The peak traction remains $f_t$, but complete separation occurs at a smaller opening for $\nu>0$. The resulting traction–opening law and its integral are

$$
\begin{aligned}
\sigma_{\mathrm{2D}}(w)
&=f_t\left(1-\frac{w}{(1-\nu^2)w_c}\right),
\qquad 0\leq w\leq(1-\nu^2)w_c,\\[6pt]
G_{\mathrm{eff}}&=(1-\nu^2)G_f.
\end{aligned}
$$

Thus the restrained solution recovers the prescribed fracture energy only at $\nu=0$. This dependence on transverse restraint complements the numerical observations of [Khayaz et al. (2025)](https://doi.org/10.1016/j.engfracmech.2025.111679) on fracture toughness in hybrid phase-field formulations.

Releasing the lateral restraint changes the compatibility conditions. For traction-free sides and $\nu>0$, the [compatibility theorem](LeanPF/PlaneStress/FreeBoundaryRigidity.lean#L98) rules out the original one-dimensional profile under its regularity and active damage assumptions. In the finite element solutions, damage varies across the strip height.

![Fracture in two dimensions](assets/figures/plane-stress.png)

*At $\nu=0.2$ and $d_*=0.8$, the free sides allow transverse variations in damage and give rise to shear stress within the band. The markers trace finite element equilibria up to $d_*=0.8$.*

## Additional insights

**Damage irreversibility**. Consider two profiles with a common inverse law and a fixed crack center. Suppose peak damage increases while the loading coefficient stays constant or decreases. Pointwise damage irreversibility then holds if and only if the band width does not decrease. For the power family of [Wu (2024)](https://doi.org/10.1016/j.jmps.2024.105841), this holds precisely when the traction order $p$ satisfies $p\geq1$. Extending the geometry to $0<p<1$ produces shrinking bands.

**Scaling and relaxation**. The same product $A_b=ba_0(b)$ that determines the traction–opening law also classifies the one-dimensional variational limits. For displacement and integrity in the product $L^1$ topology, a $\Gamma$-limit exists if and only if $A_b$ converges in $[0,\infty]$ as $b\to0$. For states with limiting integrity equal to one almost everywhere, the classification is

$$
\begin{cases}
A_b\to0,
&\text{Griffith fracture},\\[4pt]
A_b\to A\in(0,\infty),
&\text{Cohesive fracture},\\[4pt]
A_b\to\infty,
&\text{Zero energy for every displacement}.
\end{cases}
$$

In the cohesive regime, we also formalize the relaxation of the sharp cohesive energy. For related variational results, see [Conti et al. (2016)](https://doi.org/10.1016/j.anihpc.2015.02.001) and [Alessi et al. (2026)](https://doi.org/10.1137/25M1759781).

**Global stability**. Consider a bar with intact ends under prescribed displacement. If the full band fits inside the bar, the partially damaged equilibrium minimizes the total energy globally whenever

$$
L\leq\ell_{\mathrm{ch}},
\qquad
\ell_{\mathrm{ch}}=\frac{E_0G_f}{f_t^2},
$$

where $\ell_{\mathrm{ch}}$ is the characteristic material length.

**Exact reconstruction on a single element**. Among fixed uniform meshes, only a single element spanning the half band reproduces the entire opening law exactly. For $z>0$, exact compliance integration gives

$$
W_1(z)=1-z,
\qquad W_1'(z)=-1.
$$

**Formula corrections**. We also identify three formula corrections in [Wu (2024)](https://doi.org/10.1016/j.jmps.2024.105841). Let $\mu$, $\omega$, and $\varpi$ denote the auxiliary, degradation, and dissipation functions, respectively. In Eq. (2.22), the condition $\mu'=O(\omega^2)$ is [incompatible](LeanPF/Wu2018/Constitutive.lean#L107) with $\mu\to\infty$ as $d\to1^-$. Since $\varpi'=-\omega^2\mu'$, the condition $\varpi'\to0$ requires $\mu'=o(\omega^{-2})$. In Eq. (4.5), the lower integration limit should be $d$, and the integral requires a factor of $b$. The [damage rate](LeanPF/Wu2018/Profile.lean#L357) in Eq. (4.34) is missing a factor of $\cos^2(x/b)$. The conclusion on irreversibility remains unchanged.

## Formalization and reproduction

We formalize the linked theorems in Lean 4 with Mathlib. All project modules pass independent kernel replay. The proofs use only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. The [result index](verification/formalization.json) distinguishes formal proofs from analytical arguments and numerical evidence.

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

The project pins Lean and Mathlib to version 4.36.0. Install [elan](https://lean-lang.org/install/manual/) and [uv](https://docs.astral.sh/uv/), then run the following commands from the repository root.

```bash
bash scripts/cache.sh
lake build
bash scripts/check.sh
```

The quick check verifies declaration coverage, axiom dependencies, and the [declaration graph](verification/proof_graph.json). Full verification also replays the proofs, runs symbolic and numerical tests, and reassembles the finite element residuals from archived fields.

For full verification and figure reproduction, place [`Lean-PF-data-v1.0.0.zip`](https://github.com/dazhizhao/Lean-PF/releases/download/v1.0.0/Lean-PF-data-v1.0.0.zip) beside the repository directory. The installer also accepts an HTTPS URL and checks each file against the [data manifest](experiments/release_atlas/manifest.json).

```bash
uv sync --locked
uv run --locked python -m experiments.release_atlas.data ../Lean-PF-data-v1.0.0.zip
bash scripts/check_all.sh
uv run --locked python -m experiments.release_atlas.run --plot-only
```

To rerun all five experiments, check the results against numerical tolerances, and plot the recomputed data, run

```bash
uv run --locked python -m experiments.release_atlas.run --compute-only
uv run --locked python -m experiments.release_atlas.run --plot-only --source recomputed
```

Append an experiment code (`E01` through `E05`) to select one group. The figures in `output/figures/` use Times New Roman. For a compatible redraw, install Liberation Serif and add `--font "Liberation Serif"`. Set `LEANPF_FONTS` to a directory of locally installed TTFs if needed.

To regenerate the [static proof atlases](visualization/README.md), install Liberation Sans and run `bash visualization/build.sh`.

## Citation and license

If you use Lean-PF in your research, please cite it using [CITATION.cff](CITATION.cff). The source code is available under the [Apache License 2.0](LICENSE). The original scientific figures and numerical data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [asset credits](assets/NOTICE) and [third-party notices](visualization/NOTICE) for details.
