module

public import LeanPF.Wu2018.Response

/-!
# First variation of the one-dimensional surface functional

W18 (2.10), (2.14b), (2.15). Fixed interval, classical fields and freely varying
endpoint traces. The polynomial extension of the surface functional permits
two-sided test directions. Unilateral admissibility is a distinct condition.
-/

@[expose] public section

namespace LeanPF.Wu
open Real Set MeasureTheory
open scoped Topology

/-- A continuous scalar field and a continuous representative of its interior derivative. -/
structure FieldPair (T : ℝ) (u v : ℝ → ℝ) : Prop where
  value : ContinuousOn u (Icc 0 T)
  slope : ContinuousOn v (Icc 0 T)
  diff : ∀ x ∈ Ioo 0 T, HasDerivAt u (v x) x

/-- W18 (2.10) along a straight variation. The parameter `r` varies damage by `r * η`,
and its spatial gradient by `r * ξ`. Use `b = 1` in normalized coordinates `t = x / b`. -/
noncomputable def surfacePath (b T : ℝ) (d v η ξ : ℝ → ℝ) (r : ℝ) :=
  (∫ x in (0 : ℝ)..T, α (d x + r * η x) + b^2 * (v x + r * ξ x)^2) / (π * b)

/-- Bulk coefficient in the first variation, before division by `π b`. -/
noncomputable def bulk (b : ℝ) (d q : ℝ → ℝ) (x : ℝ) :=
  2 * (1 - d x) - 2 * b^2 * q x

variable {b T : ℝ} {d v q η ξ : ℝ → ℝ}

theorem FieldPair.perturb (hd : FieldPair T d v) (hη : FieldPair T η ξ) (r : ℝ) :
    FieldPair T (fun x => d x + r * η x) (fun x => v x + r * ξ x) :=
  ⟨hd.value.add (continuousOn_const.mul hη.value), hd.slope.add (continuousOn_const.mul hη.slope),
    fun x hx => (hd.diff x hx).add ((hη.diff x hx).const_mul r)⟩

/-- The path integral exists for every real variation parameter, independent of admissibility. -/
theorem surfacePath_integrable (hT : 0 < T) (hd : FieldPair T d v) (hη : FieldPair T η ξ)
    (b r : ℝ) :
    IntervalIntegrable (fun x => α (d x + r * η x) + b^2 * (v x + r * ξ x)^2)
      volume 0 T := by
  have hp := hd.perturb hη r
  unfold α
  exact ContinuousOn.intervalIntegrable_of_Icc hT.le
    (((continuousOn_const.mul hp.value).sub (hp.value.pow 2)).add
      (continuousOn_const.mul (hp.slope.pow 2)))

/-- Exact quadratic expansion of the surface integral for a straight perturbation. -/
theorem surfacePath_expansion (hT : 0 < T) (hd : FieldPair T d v) (hη : FieldPair T η ξ)
    (hb : 0 < b) (r : ℝ) :
    surfacePath b T d v η ξ r =
      ((∫ x in (0 : ℝ)..T, α (d x) + b^2 * (v x)^2) +
        r * (∫ x in (0 : ℝ)..T, 2 * (1 - d x) * η x + 2 * b^2 * v x * ξ x) +
        r^2 * (∫ x in (0 : ℝ)..T, b^2 * (ξ x)^2 - (η x)^2)) / (π*b) := by
  let f (x : ℝ) := α (d x) + b^2 * (v x)^2
  let g (x : ℝ) := 2 * (1 - d x) * η x + 2 * b^2 * v x * ξ x
  let k (x : ℝ) := b^2 * (ξ x)^2 - (η x)^2
  have fi : IntervalIntegrable f volume 0 T := by
    simpa [f] using surfacePath_integrable hT hd hη b 0
  have gi : IntervalIntegrable g volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT.le
      (((continuousOn_const.mul (continuousOn_const.sub hd.value)).mul hη.value).add
        ((continuousOn_const.mul hd.slope).mul hη.slope))
  have ki : IntervalIntegrable k volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT.le
      ((continuousOn_const.mul (hη.slope.pow 2)).sub (hη.value.pow 2))
  unfold surfacePath
  apply (div_left_inj₀ (mul_pos pi_pos hb).ne').mpr
  have expansion : ∀ x, α (d x + r * η x) + b^2 * (v x + r * ξ x)^2 =
      f x + r * g x + r^2 * k x := by
    intro x
    unfold f g k α
    ring
  simp_rw [expansion]
  rw [intervalIntegral.integral_add (fi.add (gi.const_mul r)) (ki.const_mul (r^2)),
    intervalIntegral.integral_add fi (gi.const_mul r),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Directional derivative of the integrated quadratic functional. The exact remainder
is quadratic in `r`; no interchange of differentiation and integration is assumed. -/
theorem surfacePath_derivative (hT : 0 < T) (hd : FieldPair T d v) (hη : FieldPair T η ξ)
    (hb : 0 < b) :
    HasDerivAt (surfacePath b T d v η ξ)
      ((∫ x in (0 : ℝ)..T, 2 * (1 - d x) * η x + 2 * b^2 * v x * ξ x) / (π*b)) 0 := by
  let f (x : ℝ) := α (d x) + b^2 * (v x)^2
  let g (x : ℝ) := 2 * (1 - d x) * η x + 2 * b^2 * v x * ξ x
  let k (x : ℝ) := b^2 * (ξ x)^2 - (η x)^2
  have eq : surfacePath b T d v η ξ = fun r =>
      ((∫ x in (0 : ℝ)..T, f x) + r * (∫ x in (0 : ℝ)..T, g x) +
        r^2 * (∫ x in (0 : ℝ)..T, k x)) / (π*b) := by
    funext r
    exact surfacePath_expansion hT hd hη hb r
  rw [eq]
  have diff := ((((hasDerivAt_id' (0 : ℝ)).mul_const (∫ x in (0 : ℝ)..T, g x)).const_add
    (∫ x in (0 : ℝ)..T, f x)).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const
      (∫ x in (0 : ℝ)..T, k x))).fun_div (hasDerivAt_const 0 (π*b)) (mul_pos pi_pos hb).ne'
  apply diff.congr_deriv
  norm_num [g]
  have := pi_pos
  field_simp

/-- Integration by parts retaining both boundary contributions. -/
theorem surface_first_variation (hT : 0 < T) (hd : FieldPair T d v) (hv : FieldPair T v q)
    (hη : FieldPair T η ξ) (hb : 0 < b) :
    HasDerivAt (surfacePath b T d v η ξ)
      (((∫ x in (0 : ℝ)..T, bulk b d q x * η x) +
        2 * b^2 * (v T * η T - v 0 * η 0)) / (π*b)) 0 := by
  have hq := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hT.le hv.slope
  have hξ := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hT.le hη.slope
  have bc : (∫ x in (0 : ℝ)..T, q x * η x + v x * ξ x) = v T * η T - v 0 * η 0 := by
    apply intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt _ _ _ _ hq hξ
    · rw [uIcc_of_le hT.le]
      exact hv.value
    · rw [uIcc_of_le hT.le]
      exact hη.value
    · rw [min_eq_left hT.le, max_eq_right hT.le]
      exact hv.diff
    · rw [min_eq_left hT.le, max_eq_right hT.le]
      exact hη.diff
  have hbulk : IntervalIntegrable (fun x => bulk b d q x * η x) volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT.le
      (((continuousOn_const.mul (continuousOn_const.sub hd.value)).sub
        (continuousOn_const.mul hv.slope)).mul hη.value)
  have hi : IntervalIntegrable (fun x => q x * η x + v x * ξ x) volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT.le
      ((hv.slope.mul hη.value).add (hv.value.mul hη.slope))
  apply (surfacePath_derivative hT hd hη hb).congr_deriv
  rw [← bc, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hbulk (hi.const_mul (2*b^2))]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  unfold bulk
  ring

/-- W18 (2.14b). For free, two-sided test traces, the first variation is purely
bulk for every test field if and only if both natural boundary fluxes vanish.
With prescribed traces, the necessity argument would not be available. -/
theorem surface_neumann_iff (hb : 0 < b) (hT : 0 < T) (hd : FieldPair T d v)
    (hv : FieldPair T v q) :
    (∀ η ξ, FieldPair T η ξ → HasDerivAt (surfacePath b T d v η ξ)
      ((∫ x in (0 : ℝ)..T, bulk b d q x * η x) / (π*b)) 0) ↔ v 0 = 0 ∧ v T = 0 := by
  constructor
  · intro h
    have zeroTrace : ∀ η ξ, FieldPair T η ξ → v T * η T - v 0 * η 0 = 0 := by
      intro η ξ hη
      have he := (surface_first_variation hT hd hv hη hb).unique (h η ξ hη)
      have e := (div_left_inj₀ (mul_pos pi_pos hb).ne').mp he
      exact (mul_eq_zero.mp (add_eq_left.mp e)).resolve_left (by positivity)
    have one := zeroTrace (fun _ => 1) (fun _ => 0) ⟨continuousOn_const,
      continuousOn_const, fun x _ => hasDerivAt_const x 1⟩
    have lin := zeroTrace (fun x => x) (fun _ => 1) ⟨continuousOn_id,
      continuousOn_const, fun x _ => hasDerivAt_id' x⟩
    have he : v T = 0 := (mul_eq_zero.mp (by simpa using lin : v T * T = 0)).resolve_right hT.ne'
    exact ⟨by simpa [he] using one, he⟩
  · rintro ⟨hl,hr⟩ η ξ hη
    simpa [hl,hr] using surface_first_variation hT hd hv hη hb

/-- W17 (B.1a) integrated against a test field, using W18 (2.15) in coordinates
`t = x / b`. The factor `b` is the Jacobian on the driving-work side. The
active equality is a physical hypothesis, not a consequence of irreversibility alone. -/
theorem Band.weak_balance {M : Material} {A σ : ℝ} (h : Band M b A σ T d v)
    (hη : FieldPair T η ξ) :
    IntervalIntegrable (fun t => b * (σ^2/(2*M.E)) * deriv (phi A) (d t) * η t) volume 0 T ∧
    HasDerivAt (fun r => M.G * surfacePath 1 T d v η ξ r)
      (∫ t in (0 : ℝ)..T, b * (σ^2/(2*M.E)) * deriv (phi A) (d t) * η t) 0 := by
  let k := π*(b*A)*σ^2/(2*M.E*M.G)
  let q (t : ℝ) := (1-d t) - k/(1-d t)^3
  have hq : ContinuousOn q (Icc 0 T) :=
    (continuousOn_const.sub h.field).sub (continuousOn_const.div
      ((continuousOn_const.sub h.field).pow 3)
      (fun t ht => pow_ne_zero _ (sub_pos.mpr (h.unsaturated t ht)).ne'))
  have hd : FieldPair T d v := ⟨h.field, h.slope, fun t ht => (h.active t ht).1⟩
  have hv : FieldPair T v q :=
    ⟨h.slope, hq, fun t ht => (h.balance.2.2.2.1 t ht).2⟩
  have hb := (surface_neumann_iff one_pos h.span hd hv).mpr ⟨h.center,h.smooth⟩ η ξ hη
  have he : EqOn (fun t => b * (σ^2/(2*M.E)) * deriv (phi A) (d t) * η t)
      (fun t => M.G / π * (bulk 1 d q t * η t)) (Icc 0 T) := by
    intro t ht
    have eq := (active_iff M h.scale (h.unsaturated t ht) (A := A) σ (q t)).mpr rfl
    dsimp only [bulk]
    rw [mul_assoc b, eq, (alpha_hasDerivAt _).deriv]
    have := h.scale
    have := pi_pos
    field_simp
  constructor
  · have hc : ContinuousOn (fun t => M.G / π * (bulk 1 d q t * η t)) (Icc 0 T) :=
      continuousOn_const.mul (((continuousOn_const.mul (continuousOn_const.sub h.field)).sub
        (continuousOn_const.mul hq)).mul hη.value)
    exact ContinuousOn.intervalIntegrable_of_Icc h.span.le (hc.congr he)
  · apply (hb.const_mul M.G).congr_deriv
    rw [intervalIntegral.integral_congr
      (f := fun t => b * (σ^2/(2*M.E)) * deriv (phi A) (d t) * η t)
      (g := fun t => M.G / π * (bulk 1 d q t * η t)) (by rw [uIcc_of_le h.span.le]; exact he),
      intervalIntegral.integral_const_mul]
    ring

/-! ## A unilateral descent direction under dead loading -/

/-- Reduced half-band potential at fixed tensile stress, after eliminating the axial
strain. The intact-bar term, constant in the damage field, has been subtracted. -/
noncomputable def deadPotential (M : Material) (b A σ T : ℝ) (d v : ℝ → ℝ) : ℝ :=
  M.G * ((∫ t in (0 : ℝ)..T, α (d t) + (v t)^2) / π) -
    ∫ t in (0 : ℝ)..T, b * (σ^2 / (2*M.E)) * phi A (d t)

variable {M : Material} {A σ r : ℝ}

/-- Local elimination of strain at a fixed dead stress. The quadratic remainder
has positive coefficient and vanishes precisely at the equilibrium strain.
The intact-state potential has been subtracted on the left. -/
theorem dead_load_reduction (M : Material) {A x : ℝ} (ha : 0 < A) (hx : x ∈ Ico (0 : ℝ) 1)
    (σ ε : ℝ) :
    0 < omega A x * M.E ∧
    omega A x * M.E * ε^2 / 2 - σ*ε + σ^2/(2*M.E) =
      -(σ^2/(2*M.E)) * phi A x +
      omega A x * M.E / 2 * (ε - σ/(omega A x * M.E))^2 := by
  have ho : 0 < omega A x := by
    have hs := sq_pos_of_pos (sub_pos.mpr hx.2)
    exact div_pos hs (add_pos_of_pos_of_nonneg hs
      (mul_nonneg ha.le (alpha_mem_Icc (show x ∈ Icc (0 : ℝ) 1 from ⟨hx.1,hx.2.le⟩)).1))
  have he := M.Epos
  refine ⟨mul_pos ho he, ?_⟩
  rw [← compliance ha hx]
  field_simp
  ring

/-- Both terms in the reduced potential are ordinary integrals for a partial trial field. -/
theorem deadPotential_integrable (M : Material) (b A σ : ℝ) (hT : 0 < T)
    (hd : FieldPair T d v) (hlt : ∀ t ∈ Icc 0 T, d t < 1) :
    IntervalIntegrable (fun t => α (d t) + (v t)^2) volume 0 T ∧
    IntervalIntegrable (fun t => b * (σ^2 / (2*M.E)) * phi A (d t)) volume 0 T := by
  have hc : ContinuousOn (fun t => α (d t)) (Icc 0 T) :=
    (continuousOn_const.mul hd.value).sub (hd.value.pow 2)
  exact ⟨(hc.add (hd.slope.pow 2)).intervalIntegrable_of_Icc hT.le,
    ContinuousOn.intervalIntegrable_of_Icc hT.le
      (continuousOn_const.mul ((continuousOn_const.mul hc).div
        ((continuousOn_const.sub hd.value).pow 2)
        fun t ht => pow_ne_zero 2 (sub_pos.mpr (hlt t ht)).ne'))⟩

/-- Exact one-sided tangent remainder for the excess compliance at partial damage. -/
theorem phi_tangent_remainder {x w : ℝ} (hx : x < 1) (hxw : x + w < 1) (A : ℝ) :
    phi A (x+w) - phi A x - deriv (phi A) x * w =
      A * w^2 * (3*(1-x) - 2*w) / ((1-x)^3 * (1-(x+w))^2) := by
  rw [(phi_hasDerivAt A hx).deriv]
  have := sub_pos.mpr hx
  have := sub_pos.mpr hxw
  unfold phi α
  field_simp
  ring

theorem cosine_direction (T : ℝ) : FieldPair T cos (fun t => -sin t) :=
  ⟨continuous_cos.continuousOn, continuous_sin.neg.continuousOn,
    fun t _ => hasDerivAt_cos t⟩

/-- A unilateral damage increment preserves the tip value, the center symmetry,
and the strict upper damage bound. A trial state need not satisfy the natural
Neumann condition at the tip. -/
theorem Band.cosine_admissible (h : Band M b A σ T d v) (hr : 0 < r) (hr₁ : r < 1 - d 0) :
    FieldPair T (fun t => d t + r * cos t) (fun t => v t + r * -sin t) ∧
    d T + r * cos T = 0 ∧ v 0 + r * -sin 0 = 0 ∧
    ∀ t ∈ Icc 0 T, 0 ≤ d t ∧ d t ≤ d t + r * cos t ∧ d t + r * cos t < 1 := by
  have hd : FieldPair T d v := ⟨h.field, h.slope, fun t ht => (h.active t ht).1⟩
  refine ⟨hd.perturb (cosine_direction T) r, by rw [h.tip,h.span_eq]; simp, by simp [h.center], ?_⟩
  intro t ht
  have hc := cos_nonneg_of_mem_Icc (x := t)
    ⟨by linarith [ht.1, pi_pos], h.span_eq ▸ ht.2⟩
  have hm : d t ∈ Icc 0 (d 0) := by
    have hh := profile_mem_Icc h.height.1.le h.height.2.le t
    rw [h.balance.eq_profile h.span.le (h.inside 0 ⟨le_rfl,h.span⟩) h.center ht]
    simpa only [sub_sub_cancel] using hh
  exact ⟨hm.1, le_add_of_nonneg_right (mul_nonneg hr.le hc),
    by linarith [hm.2, mul_le_mul_of_nonneg_left (cos_le_one t) hr.le]⟩

/-- Since the two quadratic coefficients have identical integrals on the active half-band,
the entire change of the surface term equals its first-order part on this path. -/
theorem Band.cosine_surface (h : Band M b A σ T d v) (r : ℝ) :
    M.G * ((∫ t in (0 : ℝ)..T, α (d t + r * cos t) + (v t + r * -sin t)^2) / π) =
    M.G * ((∫ t in (0 : ℝ)..T, α (d t) + (v t)^2) / π) +
      r * (∫ t in (0 : ℝ)..T, b * (σ^2/(2*M.E)) * deriv (phi A) (d t) * cos t) := by
  have hd : FieldPair T d v := ⟨h.field, h.slope, fun t ht => (h.active t ht).1⟩
  have he := surfacePath_expansion h.span hd (cosine_direction T) one_pos r
  have hs := (h.weak_balance (cosine_direction T)).2.unique
    ((surfacePath_derivative h.span hd (cosine_direction T) one_pos).const_mul M.G)
  have cancel : (∫ t in (0 : ℝ)..T, sin t ^ 2 - cos t ^ 2) = 0 := by
    rw [intervalIntegral.integral_sub
      ((show Continuous (fun t => sin t ^ 2) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun t => cos t ^ 2) by fun_prop).intervalIntegrable _ _),
      integral_sin_sq, integral_cos_sq, h.span_eq]
    simp
  simp only [surfacePath, one_pow, one_mul, mul_one, neg_sq, cancel, mul_zero, add_zero] at he hs
  rw [he,hs]
  ring

/-- For a positive dead tensile load the active band admits an exact descending
damage path, even with irreversibility and an unchanged support. This statement
concerns the reduced load-controlled functional, not displacement control. -/
theorem Band.dead_load_descent (h : Band M b A σ T d v) (hr : 0 < r) (hr₁ : r < 1 - d 0) :
    deadPotential M b A σ T (fun t => d t + r * cos t) (fun t => v t + r * -sin t) <
      deadPotential M b A σ T d v := by
  let c := b * (σ ^ 2 / (2 * M.E))
  have hp : 0 < c := by
    have hs : 0 < σ := h.traction.symm ▸ mul_pos (strength_pos M h.scale h.coeff) h.height.1
    exact mul_pos h.scale (div_pos (sq_pos_of_pos hs) (mul_pos two_pos M.Epos))
  obtain ⟨hpair,_,_,ha⟩ := h.cosine_admissible hr hr₁
  have phiCont : ∀ u : ℝ → ℝ, ContinuousOn u (Icc 0 T) → (∀ t ∈ Icc 0 T, u t < 1) →
      ContinuousOn (fun t => c * phi A (u t)) (Icc 0 T) := by
    intro u hu hlt
    unfold phi α
    exact continuousOn_const.mul ((continuousOn_const.mul
      ((continuousOn_const.mul hu).sub (hu.pow 2))).div ((continuousOn_const.sub hu).pow 2)
      fun t ht => pow_ne_zero 2 (sub_pos.mpr (hlt t ht)).ne')
  have h₀ := phiCont d h.field h.unsaturated
  have h₁ := phiCont _ hpair.value (fun t ht => (ha t ht).2.2)
  have hlin : ContinuousOn (fun t => c * deriv (phi A) (d t) * cos t) (Icc 0 T) := by
    have eq : EqOn (fun t => deriv (phi A) (d t)) (fun t => 2*A/(1-d t)^3) (Icc 0 T) :=
      fun t ht => (phi_hasDerivAt A (h.unsaturated t ht)).deriv
    have dc : ContinuousOn (fun t => 2*A/(1-d t)^3) (Icc 0 T) :=
      continuousOn_const.div ((continuousOn_const.sub h.field).pow 3)
        fun t ht => pow_ne_zero 3 (sub_pos.mpr (h.unsaturated t ht)).ne'
    exact (continuousOn_const.mul (dc.congr eq)).mul continuous_cos.continuousOn
  have strict : ∀ t ∈ Ico 0 T, c * phi A (d t) + r * (c * deriv (phi A) (d t) * cos t) <
      c * phi A (d t + r * cos t) := by
    intro t ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1,ht.2.le⟩
    have hx := h.unsaturated t ht'
    have hxw := (ha t ht').2.2
    have htT := h.span_eq
    have hcos : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos],
      by linarith [ht.2]⟩
    have pos : 0 < phi A (d t + r * cos t) - phi A (d t) -
        deriv (phi A) (d t) * (r * cos t) := by
      rw [phi_tangent_remainder hx hxw]
      exact div_pos (mul_pos (mul_pos h.coeff (sq_pos_of_pos (mul_pos hr hcos)))
        (by linarith)) (mul_pos (pow_pos (sub_pos.mpr hx) 3) (sq_pos_of_pos (sub_pos.mpr hxw)))
    linarith only [mul_pos hp pos]
  have lt : (∫ t in (0 : ℝ)..T, c * phi A (d t) + r * (c * deriv (phi A) (d t) * cos t)) <
      ∫ t in (0 : ℝ)..T, c * phi A (d t + r * cos t) := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h.span
      (h₀.add (continuousOn_const.mul hlin)) h₁
    · intro t ht
      rcases ht.2.eq_or_lt with he|hlt
      · rw [he, h.span_eq]
        simp
      · exact (strict t ⟨ht.1.le,hlt⟩).le
    · exact ⟨0, ⟨le_rfl,h.span.le⟩, strict 0 ⟨le_rfl,h.span⟩⟩
  rw [intervalIntegral.integral_add (h₀.intervalIntegrable_of_Icc h.span.le)
    ((hlin.intervalIntegrable_of_Icc h.span.le).const_mul r), intervalIntegral.integral_const_mul r]
    at lt
  unfold deadPotential
  rw [h.cosine_surface]
  dsimp only [c] at lt
  linarith only [lt]

/-- No right-sided local minimum along the admissible cosine path. -/
theorem Band.no_dead_load_local_min (h : Band M b A σ T d v) :
    ¬ IsLocalMinOn (fun r => deadPotential M b A σ T
      (fun t => d t + r * cos t) (fun t => v t + r * -sin t)) (Ico 0 (1-d 0)) 0 := by
  intro hmin
  let P (r : ℝ) := deadPotential M b A σ T
    (fun t => d t + r * cos t) (fun t => v t + r * -sin t)
  have hi : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 (1-d 0) := Ioo_mem_nhdsGT h.height.1
  have hle : ∀ᶠ r : ℝ in 𝓝[>] 0, P 0 ≤ P r :=
    Filter.Eventually.filter_mono
      (nhdsWithin_le_of_mem (Filter.mem_of_superset hi Ioo_subset_Ico_self)) hmin
  obtain ⟨r,hr,he⟩ := (hi.and hle).exists
  have e0 : P 0 = deadPotential M b A σ T d v := by simp [P]
  rw [e0] at he
  exact (h.dead_load_descent hr.1 hr.2).not_ge he

end LeanPF.Wu
