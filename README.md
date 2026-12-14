# Formalizing Length-Scale Insensitivity in Phase-Field Fracture

We formalize Wu and Nguyen's (2018) theory of length scale insensitivity in phase-field fracture using Lean 4 and uncover several interesting insights along the way.

<p align="center">
  <img src="assets/dendrite.png" width="680" alt="Proof atlas of Lean-PF">
</p>

Proof atlas. Branches represent module imports, and terminal nodes represent mathematical declarations. We adapted the visualization from Markus J. Buehler’s [formalization of multiscale fracture](https://github.com/lamm-mit/multiscale-fracture-lean).

<!-- Interactive proof explorer: reserved for a future release. -->

## Length scale insensitivity

[Wu and Nguyen (2018)](https://doi.org/10.1016/j.jmps.2018.06.006) developed a phase-field model for cohesive fracture with a traction–opening law independent of the regularization length. We consider its associated linear softening formulation for a single damage band in a one-dimensional bar.

Let $`d\in[0,1]`$ denote damage, $`b>0`$ the regularization length, and $`a_0>0`$ the degradation parameter. The geometric and degradation functions are

```math
\alpha(d)=2d-d^2,
\qquad
\omega(d)=\frac{(1-d)^2}{(1-d)^2+a_0\alpha(d)}.
```

Fix Young's modulus $`E_0`$ and the fracture energy $`G_f`$. Two parameter pairs give the same traction–opening law if and only if they have the same product $`ba_0`$. Matching the prescribed tensile strength $`f_t`$ requires

```math
ba_0=\frac{2E_0G_f}{\pi f_t^2}.
```

The traction $`\sigma`$ then decreases linearly with crack opening $`w`$. The cohesive law and the critical opening $`w_c`$ are

```math
\sigma(w)=f_t\left(1-\frac{w}{w_c}\right),
\qquad
w_c=\frac{2G_f}{f_t},
\qquad 0\leq w\leq w_c,
```

where the endpoint values follow by continuity.

![Length scale insensitivity](assets/figures/scaling.png)

Keeping $`ba_0`$ constant preserves the entire traction–opening curve. Holding $`a_0`$ fixed instead changes the peak traction and critical opening but preserves the area under the curve.

## When discrete gradients disagree with continuum material sensitivities

The continuum law gives the opening directly. In a phase-field simulation, we often reconstruct it from the damage profile (see [Yoshioka et al. (2020)](https://doi.org/10.1016/j.cma.2020.113210)). Near complete fracture, how fine must the mesh be to recover both the opening and its derivative?

Let $`z=1-d_*`$ denote the remaining integrity at the band center, where $`d_*`$ is the central damage. The corresponding normalized opening is $`W(z)=w/w_c=1-z`$. Dividing the half band into $`N`$ uniform elements of length $`h`$ gives a normalized mesh size $`H=h/b=\pi/(2N)`$. We reconstruct $`W_N(z)`$ at the prescribed continuum stress by integrating the compliance of the piecewise linear integrity interpolant exactly.

Primes denote derivatives with respect to $`z`$ at fixed $`N`$. As $`N\to\infty`$ and $`z\to0^+`$, we obtain

```math
\begin{aligned}
W_N\to1
&\iff \frac{H}{z}\to0,\\
(W_N,W_N')\to(1,-1)
&\iff \frac{H}{z^{3/2}}\to0.
\end{aligned}
```

Resolving the derivative therefore requires a finer mesh near complete fracture. In the regime $`H/z\to0`$, the leading errors satisfy

```math
W_N-W\sim-\frac{H^2}{16z^2},
\qquad
W_N'-W'\sim\frac{H^2}{8z^3}.
```

The derivative error carries an extra factor of $`1/z`$. Along the critical path $`z=H^{2/3}`$, the opening error vanishes while the slope error tends to $`1/8`$.

![Forward and gradient convergence](assets/figures/gradients.png)

The opening converges along all three refinement paths. The absolute error in its derivative tends to zero, approaches $`1/8`$, or diverges.

This slope error can reverse the sign of a material sensitivity. Let $`g=G_f/G_0`$ and $`s=\sigma/f_t`$ denote the normalized fracture energy and stress, respectively, with $`G_0`$ a reference fracture energy. For a bar of half-length $`L`$, take $`Lf_t^2/(E_0G_0)=0.95`$. On each mesh, we choose the end displacement so that the smaller reconstructed root is $`z=H^{2/3}`$ at $`g=1`$. We hold this displacement fixed during differentiation. Although both stresses converge to zero, their material sensitivities satisfy

```math
\frac{\partial s_{\mathrm{continuum}}}{\partial g}\to20,
\qquad
\frac{\partial s_{\mathrm{discrete}}}{\partial g}\to-\frac{40}{3}.
```

Forward and reverse automatic differentiation, implicit differentiation, discrete adjoints, and finite differences agree on the negative discrete sensitivity. [Giles and Ulbrich (2010)](https://doi.org/10.1137/080727464) studied a related question about the convergence of sensitivity approximations.

A separate experiment with coupled displacement and damage finite elements reveals another mechanism. The discrete and continuum stress sensitivities have the same sign, while the stress residuals have opposite signs. A single step along the discrete descent direction reduces the discrete objective by 68% and increases its continuum counterpart by 36%. These findings could inform the development of gradient error estimators and adaptive discretization strategies, particularly for material identification and inverse design with differentiable simulations.

## Spatial confinement turns softening into hardening

The unconfined band has a natural width of $`\pi b`$. Suppose damage is confined to a window of total width $`D`$ with intact boundaries. [Hansen-Dörr et al. (2019)](https://doi.org/10.1016/j.cma.2018.11.020) studied a related interaction between interface width and fracture regularization. Under the original strength calibration, the width ratio $`r=D/(\pi b)`$ determines the limiting cohesive response.

```math
\begin{cases}
r\geq1, &\text{Linear softening},\\
\frac12\leq r\lt 1, &\text{Softening with increased work of separation},\\
0\lt r\lt \frac12, &\text{Hardening followed by softening}.
\end{cases}
```

The peak traction $`\sigma_{\max}`$ exceeds $`f_t`$ only below the half-width threshold and satisfies

```math
\frac{\sigma_{\max}}{f_t}=
\begin{cases}
\displaystyle\frac{1}{\sin(\pi r)}, &0\lt r\lt \frac12,\\
1,&r\geq\frac12.
\end{cases}
```

The work of separation $`G_{\mathrm{eff}}`$ increases as soon as the full band no longer fits. Integrating the limiting traction–opening law gives

```math
\frac{G_{\mathrm{eff}}}{G_f}=
\begin{cases}
\displaystyle r+\frac{2}{\pi}\cot\left(\frac{\pi r}{2}\right), &0\lt r\lt 1,\\
1,&r\geq1.
\end{cases}
```

![Hardening under spatial confinement](assets/figures/confinement.png)

For $`1/2\leq r<1`$, the area under the curve increases even though the peak traction remains $`f_t`$. Below $`r=1/2`$, traction initially rises with opening. The dependence of cohesive responses on the available damage width could offer a way to tailor fracture properties through geometry, e.g., in architected materials, thin-walled structures, and material interfaces.

## The role of transverse deformation in cohesive fracture

Even when the full damage band fits inside a strip, the lateral boundary conditions affect its cohesive response. Consider a strip under plane stress with its sides restrained against transverse displacement. The hybrid Rankine formulation of Wu and Nguyen then admits an analytical solution with the one-dimensional damage profile. At the same central damage, the opening depends on Poisson's ratio $`\nu`$ through

```math
w_{\mathrm{2D}}=(1-\nu^2)w_{\mathrm{1D}},
\qquad 0\leq\nu<\frac12.
```

The peak traction remains $`f_t`$, but complete separation occurs at a smaller opening for $`\nu>0`$. The resulting traction–opening law and its integral are

```math
\begin{aligned}
\sigma_{\mathrm{2D}}(w)
&=f_t\left(1-\frac{w}{(1-\nu^2)w_c}\right),
\qquad 0\leq w\leq(1-\nu^2)w_c,\\
G_{\mathrm{eff}}&=(1-\nu^2)G_f.
\end{aligned}
```

Thus the restrained solution recovers the prescribed fracture energy only at $`\nu=0`$. This dependence on transverse restraint complements the numerical observations of [Khayaz et al. (2025)](https://doi.org/10.1016/j.engfracmech.2025.111679) on fracture toughness in hybrid phase-field formulations.

Releasing the lateral restraint changes the compatibility conditions. For traction-free sides and $`\nu>0`$, the compatibility theorem rules out the original one-dimensional profile under its regularity and active damage assumptions. In the finite element solutions, damage varies across the strip height. These results could inform the development of cohesive phase-field models that account for transverse deformation, particularly in multiaxial fracture, constrained solids, and heterogeneous materials.

![Fracture in two dimensions](assets/figures/plane-stress.png)

At $`\nu=0.2`$ and $`d_*=0.8`$, the free sides allow transverse variations in damage and give rise to shear stress within the band. The markers trace finite element equilibria up to $`d_*=0.8`$.

## Additional insights

**Damage irreversibility.** Consider two profiles with a common inverse law and a fixed crack center. Suppose peak damage increases while the loading coefficient stays constant or decreases. Pointwise damage irreversibility then holds if and only if the band width does not decrease. For the power family of [Wu (2024)](https://doi.org/10.1016/j.jmps.2024.105841), this holds precisely when the traction order $`p`$ satisfies $`p\geq1`$. Extending the geometry to $`0<p<1`$ produces shrinking bands.

**Scaling and relaxation.** The same product $`A_b=ba_0(b)`$ that determines the traction–opening law also classifies the one-dimensional variational limits. For displacement and integrity in the product $`L^1`$ topology, a $`\Gamma`$-limit exists if and only if $`A_b`$ converges in $`[0,\infty]`$ as $`b\to0`$. For states with limiting integrity equal to one almost everywhere, the classification is

```math
\begin{cases}
A_b\to0,
&\text{Griffith fracture},\\
A_b\to A\in(0,\infty),
&\text{Cohesive fracture},\\
A_b\to\infty,
&\text{Zero energy for every displacement}.
\end{cases}
```

In the cohesive regime, we also formalize the relaxation of the sharp cohesive energy. For related variational results, see [Conti et al. (2016)](https://doi.org/10.1016/j.anihpc.2015.02.001) and [Alessi et al. (2026)](https://doi.org/10.1137/25M1759781). The connection between finite length scale responses and their variational limits could guide the choice of regularization parameters and the construction of phase-field models for different fracture regimes.

**Global stability.** Consider a bar with intact ends under prescribed displacement. If the full band fits inside the bar, the partially damaged equilibrium minimizes the total energy globally whenever

```math
L\leq\ell_{\mathrm{ch}},
\qquad
\ell_{\mathrm{ch}}=\frac{E_0G_f}{f_t^2},
```

where $`\ell_{\mathrm{ch}}`$ is the characteristic material length.

**Exact reconstruction on a single element.** Among fixed uniform meshes, only a single element spanning the half band reproduces the entire opening law exactly. For $`z>0`$, exact compliance integration gives

```math
W_1(z)=1-z,
\qquad W_1'(z)=-1.
```

**Notes on the formulation.** In revisiting the formulation of [Wu (2024)](https://doi.org/10.1016/j.jmps.2024.105841), we noted a few expressions that could benefit from clarification. Let $`\mu`$, $`\omega`$, and $`\varpi`$ denote the auxiliary, degradation, and dissipation functions, respectively. In Eq. (2.22), the endpoint condition $`\varpi'\to0`$ corresponds to $`\mu'=o(\omega^{-2})`$. The inverse profile in Eq. (4.5) takes the lower integration limit $`d`$ and a prefactor $`b`$, while the damage rate in Eq. (4.34) includes a factor of $`\cos^2(x/b)`$. The conclusion on damage irreversibility remains unchanged.

## Perspective

We see formal verification as a means of scientific discovery. Revisiting classical theories through machine-checked mathematics can reveal hidden assumptions, unexpected behaviors, and new directions for computational mechanics.

## Formalization and reproduction

The formalization uses Lean 4 and Mathlib. All modules pass independent kernel replay, and the proofs rely only on the standard axioms of Lean. A complete [result index](verification/formalization.json) connects the mathematical statements to their proofs and numerical evidence.

With [Lean](https://lean-lang.org/install/manual/) installed, the library can be built and verified using

```bash
bash scripts/cache.sh
lake build
bash scripts/check.sh
```

The numerical data are available in the [release](https://github.com/dazhizhao/Lean-PF/releases/tag/v1.0.0). To reproduce the figures, download the [data archive](https://github.com/dazhizhao/Lean-PF/releases/download/v1.0.0/Lean-PF-data-v1.0.0.zip) beside the repository, install [uv](https://docs.astral.sh/uv/), and run

```bash
uv sync --locked
uv run --locked python -m experiments.release_atlas.data ../Lean-PF-data-v1.0.0.zip
uv run --locked python -m experiments.release_atlas.run --plot-only
```

## Acknowledgments

The formal proofs were developed with GPT-6.3 Astra and verified by the Lean kernel.

## Citation and license

If you use Lean-PF in your research, please cite it using [CITATION.cff](CITATION.cff). The source code is available under the [Apache License 2.0](LICENSE). The original scientific figures and numerical data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [asset credits](assets/NOTICE) and [third-party notices](visualization/NOTICE) for details.
