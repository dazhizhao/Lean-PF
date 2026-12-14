module

public import LeanPF.PhaseField.Ordering
public import LeanPF.Wu2018.Profile
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Transformed half-width of W24 for the optimal geometric function

Let z = 1 - d*, y = 1 - d and y² = z² + (1 - z²)sin²(s).  The transformed integrand
is the inverse square root of a secant slope of the real power function.  We use
its continuous extension at the removable singularity u = 1.
-/

@[expose] public section

open Set Real MeasureTheory

namespace LeanPF.Wu

/-- Extension of the secant slope at 1 by the true derivative. -/
noncomputable def secantP (p : ℝ) := dslope (fun x : ℝ => x ^ p) 1

theorem secantP_one (p : ℝ) : secantP p 1 = p := by
  unfold secantP
  rw [dslope_same, (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).deriv]
  simp

theorem secantP_eq {u : ℝ} (p : ℝ) (hu : u ≠ 1) :
    secantP p u = (1 - u ^ p) / (1 - u) := by
  unfold secantP
  rw [dslope_of_ne _ hu, slope_comm, slope_def_field, Real.one_rpow]

theorem secantP_pos_of_pos {p u : ℝ} (hp : 0 < p) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < secantP p u := by
  rcases hu.2.eq_or_lt with e|e
  · rw [e, secantP_one]
    linarith
  rw [secantP_eq p e.ne]
  exact div_pos (sub_pos.mpr (Real.rpow_lt_one hu.1 e (by linarith))) (sub_pos.mpr e)

theorem secantP_pos {p u : ℝ} (hp : 1 ≤ p) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < secantP p u :=
  secantP_pos_of_pos (zero_lt_one.trans_le hp) hu

theorem secantP_continuous_of_pos {p : ℝ} (hp : 0 < p) : Continuous (secantP p) := by
  rw [← continuousOn_univ]
  exact (continuousOn_dslope Filter.univ_mem).mpr
    ⟨(Real.continuous_rpow_const (show 0 ≤ p by linarith)).continuousOn,
      (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).differentiableAt⟩

theorem secantP_continuous {p : ℝ} (hp : 1 ≤ p) : Continuous (secantP p) :=
  secantP_continuous_of_pos (zero_lt_one.trans_le hp)

/-- Strict convexity compares secants even at the derivative endpoint. -/
theorem secantP_strictMono {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (secantP p) (Icc 0 1) := by
  intro x hx y hy hxy
  have hx1 := hxy.trans_le hy.2
  have hc := strictConvexOn_rpow hp
  rcases hy.2.eq_or_lt with he|he
  · rw [he, secantP_one]
    have hs := hc.slope_lt_of_hasDerivAt hx.1 (show (1 : ℝ) ∈ Ici 0 from zero_le_one)
      hx1 (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero))
    rw [secantP, dslope_of_ne _ hx1.ne, slope_comm]
    simpa only [Real.one_rpow, mul_one] using hs
  · rw [secantP_eq _ hx1.ne, secantP_eq _ he.ne]
    simpa only [Real.one_rpow] using hc.secant_strict_mono_aux3 hx.1
      (show (1 : ℝ) ∈ Ici 0 from zero_le_one) hxy he

/-- The z=0 branch explicitly assigns the limiting value off the lower endpoint. -/
noncomputable def widthRatio (z s : ℝ) : ℝ :=
  if z = 0 then 0 else z ^ 2 / (z ^ 2 + (1 - z ^ 2) * sin s ^ 2)

private theorem widthDenom_pos {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) (s : ℝ) :
    0 < z ^ 2 + (1 - z ^ 2) * sin s ^ 2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hz.1)
    (mul_nonneg (by nlinarith [hz.1, hz.2]) (sq_nonneg _))

theorem widthRatio_mem {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    widthRatio z s ∈ Icc (0 : ℝ) 1 := by
  rcases hz.1.eq_or_lt with he|he
  · simp [widthRatio, ← he]
  have h := widthDenom_pos ⟨he, hz.2⟩ s
  rw [widthRatio, ite_eq_right he.ne']
  exact ⟨div_nonneg (sq_nonneg _) h.le,
    (div_le_one h).mpr (le_add_of_nonneg_right
      (mul_nonneg (by nlinarith [hz.1, hz.2]) (sq_nonneg _)))⟩

theorem widthRatio_mono {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x ≤ y) (s : ℝ) :
    widthRatio x s ≤ widthRatio y s := by
  rcases hx.1.eq_or_lt with he|he
  · rw [← he, widthRatio, ite_eq_left rfl]
    exact (widthRatio_mem hy s).1
  have hy0 := he.trans_le hxy
  rw [widthRatio, widthRatio, ite_eq_right he.ne', ite_eq_right hy0.ne']
  rw [div_le_div_iff₀ (widthDenom_pos ⟨he, hx.2⟩ s) (widthDenom_pos ⟨hy0, hy.2⟩ s)]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy 2) (sq_nonneg (sin s))]

theorem widthRatio_at_end (z : ℝ) : widthRatio z (π / 2) = z ^ 2 := by
  by_cases hz : z = 0
  · simp [widthRatio, hz]
  simp [widthRatio, hz]

/-- Regularized dimensionless width density. -/
noncomputable def widthDensity (p z s : ℝ) := Real.sqrt (secantP p (widthRatio z s))⁻¹

theorem widthDensity_eq {z s : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioc (0 : ℝ) (π / 2)) (p : ℝ) :
    widthDensity p z s = Real.sqrt ((1 - widthRatio z s) / (1 - widthRatio z s ^ p)) := by
  have hu : widthRatio z s < 1 := by
    rw [widthRatio, ite_eq_right hz.1.ne', div_lt_one (widthDenom_pos ⟨hz.1, hz.2.le⟩ s)]
    apply lt_add_of_pos_right
    exact mul_pos (by nlinarith [hz.1, hz.2])
      (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos])))
  rw [widthDensity, secantP_eq _ hu.ne, inv_div]

theorem widthDensity_continuous_of_pos {p z : ℝ} (hp : 0 < p) (hz : z ∈ Icc (0 : ℝ) 1) :
    Continuous (widthDensity p z) := by
  have hrat : Continuous (widthRatio z) := by
    unfold widthRatio
    rcases hz.1.eq_or_lt with he|he
    · simp only [← he, ite_true]
      exact continuous_const
    simp only [ite_eq_right he.ne']
    apply Continuous.div continuous_const
    · fun_prop
    · exact fun s => (widthDenom_pos ⟨he, hz.2⟩ s).ne'
  exact (((secantP_continuous_of_pos hp).comp hrat).inv₀
    (fun s => (secantP_pos_of_pos hp (widthRatio_mem hz s)).ne')).sqrt

theorem widthDensity_continuous {p z : ℝ} (hp : 1 ≤ p) (hz : z ∈ Icc (0 : ℝ) 1) :
    Continuous (widthDensity p z) :=
  widthDensity_continuous_of_pos (zero_lt_one.trans_le hp) hz

/-- Half-width divided by the phase-field length, after the change of variables. -/
noncomputable def transformedWidth (p z : ℝ) :=
  ∫ s in (0 : ℝ)..π / 2, widthDensity p z s

theorem widthDensity_integrable {p z : ℝ} (hp : 1 ≤ p) (hz : z ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (widthDensity p z) volume 0 (π / 2) :=
  (widthDensity_continuous hp hz).intervalIntegrable _ _

theorem transformedWidth_linear (z : ℝ) : transformedWidth 1 z = π / 2 := by
  have h (x : ℝ) : secantP 1 x = 1 := by
    by_cases e : x = 1
    · rw [e, secantP_one]
    rw [secantP_eq _ e, Real.rpow_one, div_self (sub_ne_zero.mpr (Ne.symm e))]
  simp [transformedWidth, widthDensity, h]

/-- Strict broadening with increasing peak damage m=1-z for all real p>1. -/
theorem transformedWidth_strictAnti {p : ℝ} (hp : 1 < p) :
    StrictAntiOn (transformedWidth p) (Icc 0 1) := by
  intro x hx y hy hxy
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.pi_div_two_pos (widthDensity_continuous hp.le hy).continuousOn
    (widthDensity_continuous hp.le hx).continuousOn ?_ ?_
  · intro s _
    apply Real.sqrt_le_sqrt
    exact inv_anti₀ (secantP_pos hp.le (widthRatio_mem hx s))
      ((secantP_strictMono hp).monotoneOn (widthRatio_mem hx s)
        (widthRatio_mem hy s) (widthRatio_mono hx hy hxy.le s))
  · refine ⟨π / 2, ⟨Real.pi_div_two_pos.le, le_rfl⟩, ?_⟩
    apply Real.sqrt_lt_sqrt (inv_nonneg.mpr (secantP_pos hp.le (widthRatio_mem hy _)).le)
    apply inv_strictAnti₀ (secantP_pos hp.le (widthRatio_mem hx _))
    apply secantP_strictMono hp (widthRatio_mem hx _) (widthRatio_mem hy _)
    rw [widthRatio_at_end, widthRatio_at_end]
    nlinarith [hx.1]

theorem transformedWidth_antitone {p : ℝ} (hp : 1 ≤ p) :
    AntitoneOn (transformedWidth p) (Icc 0 1) := by
  rcases hp.eq_or_lt with he|he
  · subst p
    intro x _ y _ _
    rw [transformedWidth_linear, transformedWidth_linear]
  exact (transformedWidth_strictAnti he).antitoneOn

theorem transformedWidth_endpoints {p : ℝ} (hp : 1 ≤ p) :
    transformedWidth p 0 = π / 2 ∧ transformedWidth p 1 = π / (2 * Real.sqrt p) := by
  have h0 : secantP p 0 = 1 := by
    rw [secantP_eq _ zero_ne_one, Real.zero_rpow (by linarith)]
    norm_num
  constructor
  · simp [transformedWidth, widthDensity, widthRatio, h0]
  · simp [transformedWidth, widthDensity, widthRatio, secantP_one, Real.sqrt_inv]
    ring

/-- W24 inverse-band integral, evaluated here only on the open damage interval. -/
noncomputable def widthOriginal (p z d : ℝ) :=
  (1 - d) ^ p / √(α d) / √((1 - d) ^ (2 * p) - z ^ (2 * p))

/-- The scale-free dissipation factor in the inverse-band equation. -/
noncomputable def powerDissipation (p d : ℝ) := α d / (1 - d) ^ (2 * p)

theorem width_radicand_pos_of_pos {p z d : ℝ} (hp : 0 < p) (hz : 0 ≤ z)
    (hd : d ∈ Ioo (0 : ℝ) (1 - z)) :
    0 < α d - z ^ (2 * p) * powerDissipation p d := by
  have hdz : z < 1 - d := by linarith [hd.2]
  have ha : 0 < α d := by unfold α; nlinarith [hd.1]
  have hpow := Real.rpow_lt_rpow hz hdz (show 0 < 2 * p by linarith)
  have hpow' := Real.rpow_pos_of_pos (hz.trans_lt hdz) (2 * p)
  unfold powerDissipation
  rw [← mul_div_assoc, sub_pos, div_lt_iff₀ hpow', mul_comm]
  exact mul_lt_mul_of_pos_left hpow ha

theorem width_radicand_pos {p z d : ℝ} (hp : 1 ≤ p) (hz : 0 ≤ z)
    (hd : d ∈ Ioo (0 : ℝ) (1 - z)) :
    0 < α d - z ^ (2 * p) * powerDissipation p d :=
  width_radicand_pos_of_pos (zero_lt_one.trans_le hp) hz hd

theorem widthOriginal_eq_density_of_pos {p z d : ℝ} (hp : 0 < p) (hz : 0 ≤ z)
    (hd : d ∈ Ioo (0 : ℝ) (1 - z)) :
    widthOriginal p z d = density α (powerDissipation p) (z ^ (2 * p)) d := by
  have hdz : z < 1 - d := by linarith [hd.2]
  have hy := hz.trans_lt hdz
  have ha : 0 < α d := by unfold α; nlinarith [hd.1]
  have hpow := Real.rpow_lt_rpow hz hdz (show 0 < 2 * p by linarith)
  have hpow' := Real.rpow_pos_of_pos hy (2 * p)
  have hr := width_radicand_pos_of_pos hp hz hd
  unfold widthOriginal density
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, div_pow, div_pow, Real.sq_sqrt ha.le,
    Real.sq_sqrt (sub_nonneg.mpr hpow.le), Real.sq_sqrt hr.le, one_pow]
  have e : ((1 - d) ^ p) ^ 2 = (1 - d) ^ (2 * p) := by
    rw [mul_comm (2 : ℝ), Real.rpow_mul hy.le, Real.rpow_two]
  rw [e]
  unfold powerDissipation at hr ⊢
  field_simp

theorem widthOriginal_eq_density {p z d : ℝ} (hp : 1 ≤ p) (hz : 0 ≤ z)
    (hd : d ∈ Ioo (0 : ℝ) (1 - z)) :
    widthOriginal p z d = density α (powerDissipation p) (z ^ (2 * p)) d :=
  widthOriginal_eq_density_of_pos (zero_lt_one.trans_le hp) hz hd

private theorem width_slope_neg {z s : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) (π / 2)) : deriv (profile z) s < 0 := by
  have hs' := sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos])
  have hc : 0 < cos s := cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
  have h : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  rw [(profile_hasDerivAt hz.1 hz.2.le _).deriv]
  apply div_neg_of_neg_of_pos _ (sub_pos.mpr (profile_lt_one hz.1 hz.2.le s))
  rw [neg_mul, neg_mul]
  exact neg_lt_zero.mpr (by positivity)

private theorem width_pullback {p z s : ℝ} (hp : 0 < p) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) (π / 2)) :
    widthOriginal p z (profile z s) * deriv (profile z) s = -widthDensity p z s := by
  have hs' := sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos])
  have hc : 0 < cos s := cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
  have hβ : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have ha : 0 < α (profile z s) := by
    rw [profile_alpha hz.1.le hz.2.le]
    positivity
  have hy := sub_pos.mpr (profile_lt_one hz.1 hz.2.le s)
  have hsq : (1 - profile z s) ^ 2 = z ^ 2 + (1 - z ^ 2) * sin s ^ 2 := by
    rw [profile_sq hz.1.le hz.2.le, show sin s ^ 2 = 1 - cos s ^ 2 by
      linarith [sin_sq_add_cos_sq s]]
    ring
  have hd : profile z s ∈ Ioo (0 : ℝ) (1 - z) := by
    constructor
    · unfold α at ha
      nlinarith
    · nlinarith [hz.1, mul_pos hβ (sq_pos_of_pos hs')]
  have hr := width_radicand_pos_of_pos hp hz.1.le hd
  have hm : widthRatio z s = z ^ 2 / (1 - profile z s) ^ 2 := by
    rw [widthRatio, ite_eq_right hz.1.ne', hsq]
  have hu : widthRatio z s < 1 := by
    rw [hm, div_lt_one (sq_pos_of_pos hy)]
    nlinarith [hz.1, hd.2]
  have hu0 := (widthRatio_mem (show z ∈ Icc (0 : ℝ) 1 from ⟨hz.1.le, hz.2.le⟩) s).1
  have hup := Real.rpow_lt_one hu0 hu (show 0 < p by linarith)
  have hpw : widthRatio z s ^ p = z ^ (2 * p) / (1 - profile z s) ^ (2 * p) := by
    rw [hm, Real.div_rpow (sq_nonneg _) (sq_nonneg _), Real.rpow_mul hz.1.le,
      Real.rpow_mul hy.le, Real.rpow_two, Real.rpow_two]
  have id : α (profile z s) - z ^ (2 * p) * powerDissipation p (profile z s) =
      α (profile z s) * (1 - widthRatio z s ^ p) := by
    rw [hpw]
    unfold powerDissipation
    ring
  have hn := width_slope_neg hz hs
  rw [widthOriginal_eq_density_of_pos hp hz.1.le hd, density, id,
    widthDensity_eq hz ⟨hs.1, hs.2.le⟩,
    ← neg_eq_iff_eq_neg]
  apply (sq_eq_sq₀ (neg_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn.le)) (Real.sqrt_nonneg _)).mp
  rw [neg_sq, mul_pow, div_pow, one_pow,
    Real.sq_sqrt (mul_nonneg ha.le (sub_nonneg.mpr hup.le)),
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr hup.le)),
    profile_first_integral hz.1 hz.2.le, ← hm]
  field_simp

/-- The substitution d = profile z s is a decreasing map from 1-z to 0.
The integrability equivalence handles both singular endpoints on the damage side. -/
theorem width_change_pos {p z : ℝ} (hp : 0 < p) (hz : z ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (widthOriginal p z) volume 0 (1 - z) ∧
    (∫ d in (0 : ℝ)..1 - z, widthOriginal p z d) = transformedWidth p z := by
  have hπ := Real.pi_div_two_pos.le
  have hf : Continuous (profile z) :=
    continuous_iff_continuousAt.mpr fun x => (profile_hasDerivAt hz.1 hz.2.le x).continuousAt
  have hd : ∀ s ∈ Ioo (min 0 (π / 2)) (max 0 (π / 2)),
      HasDerivAt (profile z) (deriv (profile z) s) s :=
    fun s _ => (profile_hasDerivAt hz.1 hz.2.le s).differentiableAt.hasDerivAt
  have hn : ∀ s ∈ Ioo (min 0 (π / 2)) (max 0 (π / 2)), deriv (profile z) s ≤ 0 := by
    rw [min_eq_left hπ, max_eq_right hπ]
    exact fun _ hs => (width_slope_neg hz hs).le
  have eq : EqOn (fun s => (widthOriginal p z ∘ profile z) s * deriv (profile z) s)
      (fun s => -widthDensity p z s) (Ioo 0 (π / 2)) :=
    fun _ hs => width_pullback hp hz hs
  have hi := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos
    (g := widthOriginal p z) hf.continuousOn hd hn
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := widthOriginal p z) hf.continuousOn hd hn
  rw [profile_center hz.1.le, profile_tip] at hi he
  constructor
  · apply IntervalIntegrable.symm
    apply hi.mp
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hπ]
    exact ((widthDensity_continuous_of_pos hp ⟨hz.1.le, hz.2.le⟩).neg.continuousOn.integrableOn_Icc
      |>.mono_set Ioo_subset_Icc_self).congr_fun eq.symm measurableSet_Ioo
  · rw [intervalIntegral.integral_congr_Ioo_of_le hπ eq, intervalIntegral.integral_neg] at he
    rw [intervalIntegral.integral_symm, ← he, neg_neg]
    rfl

theorem width_change {p z : ℝ} (hp : 1 ≤ p) (hz : z ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (widthOriginal p z) volume 0 (1 - z) ∧
    (∫ d in (0 : ℝ)..1 - z, widthOriginal p z d) = transformedWidth p z :=
  width_change_pos (zero_lt_one.trans_le hp) hz

/-- Width is the full inverse integral if the peak is attained only at the center.
This extra condition rules out a finite plateau at the peak. -/
theorem InverseBand.full_integral {a g u : ℝ → ℝ} {k m D : ℝ}
    (h : InverseBand a g u k m D) (hm : 0 < m) (h0 : u 0 = m)
    (hs : ∀ x : ℝ, 0 < x → u x < m) :
    D = ∫ d in (0 : ℝ)..m, density a g k d := by
  have hq := h.inverse m ⟨hm, le_rfl⟩
  have he := (hq 0 le_rfl).mp h0.ge
  apply le_antisymm _ (sub_nonneg.mp he)
  by_contra! hlt
  exact (not_le.mpr (hs _ (sub_pos.mpr hlt))) ((hq _ (sub_pos.mpr hlt).le).mpr le_rfl)

/-- A physical half-width (divided by b) equals the transformed integral. -/
theorem InverseBand.power_width {p z D : ℝ} {u : ℝ → ℝ}
    (h : InverseBand α (powerDissipation p) u (z ^ (2 * p)) (1 - z) D)
    (hp : 1 ≤ p) (hz : z ∈ Ioo (0 : ℝ) 1)
    (h0 : u 0 = 1 - z) (hs : ∀ x : ℝ, 0 < x → u x < 1 - z) :
    D = transformedWidth p z := by
  rw [h.full_integral (sub_pos.mpr hz.2) h0 hs, ← (width_change hp hz).2]
  exact intervalIntegral.integral_congr_Ioo_of_le (sub_nonneg.mpr hz.2.le)
    (fun _ hd => (widthOriginal_eq_density hp hz.1.le hd).symm)

/-- Non-shrinking width and pointwise order for all real p ≥ 1 on the inverse branch.
Both fields are measured from one center in units of the same length b. -/
theorem higher_ordered {p z w D F : ℝ} {u v : ℝ → ℝ} (hp : 1 ≤ p)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) (hwz : w ≤ z)
    (hu : InverseBand α (powerDissipation p) u (z ^ (2 * p)) (1 - z) D)
    (hv : InverseBand α (powerDissipation p) v (w ^ (2 * p)) (1 - w) F)
    (hu0 : u 0 = 1 - z) (hup : ∀ x : ℝ, 0 < x → u x < 1 - z)
    (hv0 : v 0 = 1 - w) (hvp : ∀ x : ℝ, 0 < x → v x < 1 - w) :
    D ≤ F ∧ (∀ x : ℝ, 0 ≤ x → u x ≤ v x) := by
  have hDF : D ≤ F := by
    rw [hu.power_width hp hz hu0 hup, hv.power_width hp hw hv0 hvp]
    exact transformedWidth_antitone hp ⟨hw.1.le, hw.2.le⟩ ⟨hz.1.le, hz.2.le⟩ hwz
  refine ⟨hDF, (ordered_iff_width hu hv (sub_le_sub_left hwz _)
    (Real.rpow_le_rpow hw.1.le hwz (by linarith)) ?_
    (fun _ hd => width_radicand_pos hp hz.1.le hd)).mpr hDF⟩
  intro d hd
  have hd1 : d ≤ 1 := by linarith [hd.2, hz.1]
  exact div_nonneg (alpha_mem_Icc ⟨hd.1.le, hd1⟩).1
    (Real.rpow_nonneg (sub_nonneg.mpr hd1) _)

private theorem widthDensity_bound {p z : ℝ} (hp : 1 ≤ p) (hz : z ∈ Icc (0 : ℝ) 1)
    (s : ℝ) : ‖widthDensity p z s‖ ≤ 1 := by
  have hu := widthRatio_mem hz s
  have h1 : 1 ≤ secantP p (widthRatio z s) := by
    rcases hu.2.eq_or_lt with e|e
    · rw [e, secantP_one]
      exact hp
    rw [secantP_eq _ e.ne, le_div_iff₀ (sub_pos.mpr e), one_mul]
    exact sub_le_sub_left (Real.rpow_le_self_of_le_one hu.1 hu.2 hp) 1
  rw [Real.norm_eq_abs, widthDensity, abs_of_nonneg (Real.sqrt_nonneg _)]
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (inv_le_one_of_one_le₀ h1)

/-- The values at z=0 and z=1 are genuine one-sided limits of the transformed width. -/
theorem transformedWidth_continuous {p : ℝ} (hp : 1 ≤ p) :
    ContinuousOn (transformedWidth p) (Icc 0 1) := by
  unfold transformedWidth
  simp_rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
  apply continuousOn_of_dominated (F := widthDensity p) (bound := fun _ => (1 : ℝ))
  · exact fun z hz => (widthDensity_continuous hp hz).aestronglyMeasurable
  · exact fun z hz => .of_forall (widthDensity_bound hp hz)
  · exact integrableOn_const (measure_Ioc_lt_top.ne)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hr : ContinuousOn (fun z => widthRatio z s) (Icc 0 1) := by
      have eq : (fun z => widthRatio z s) =
          (fun z : ℝ => z ^ 2 / (z ^ 2 + (1 - z ^ 2) * sin s ^ 2)) := by
        funext z
        by_cases he : z = 0 <;> simp [widthRatio, he]
      rw [eq]
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      intro z hz
      rcases hz.1.eq_or_lt with e|e
      · have hsin := sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos])
        rw [← e]
        simpa using (sq_pos_of_pos hsin).ne'
      exact (widthDenom_pos ⟨e, hz.2⟩ s).ne'
    exact (((secantP_continuous hp).comp_continuousOn hr).inv₀
      (fun z hz => (secantP_pos hp (widthRatio_mem hz s)).ne')).sqrt

end LeanPF.Wu
