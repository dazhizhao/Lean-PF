module

public import LeanPF.Wu2018.Surface
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# A one-dimensional calibration for arbitrary profiles with intact ends

Coordinates are scaled by the phase-field length. The dimensionless surface
functional and excess compliance depend on the residual integrity y = 1 - d.
The comparison permits nonsymmetric variations, multiple wells, and moving tips.
-/

@[expose] public section
namespace LeanPF.Wu

open Real Set MeasureTheory
open scoped Topology

noncomputable def crackSurface (y : ℝ → ℝ) (a b : ℝ) :=
  (∫ x in a..b, (1 - y x ^ 2) + deriv y x ^ 2) / π

noncomputable def crackCompliance (y : ℝ → ℝ) (a b : ℝ) :=
  (∫ x in a..b, 1 / (y x) ^ 2 - 1) / π

/-- The lower truncation keeps the extension continuous. It is inactive on [m,1]. -/
noncomputable def calibrand (m u : ℝ) :=
  Real.sqrt ((1 - u ^ 2) * (1 - m ^ 2 / (max m u) ^ 2))

theorem calibrand_continuous {m : ℝ} (hm : 0 < m) : Continuous (calibrand m) := by
  unfold calibrand
  have h (x : ℝ) : max m x ^ 2 ≠ 0 := (sq_pos_of_pos (hm.trans_le (le_max_left _ _))).ne'
  fun_prop (disch := exact h _)

theorem calibrand_sq {m u : ℝ} (hm : 0 < m) (hu : u ∈ Icc m 1) :
    calibrand m u ^ 2 = 1 - u ^ 2 - m ^ 2 * (1 / u ^ 2 - 1) := by
  have hp := hm.trans_le hu.1
  have h₀ : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.2]
  have h₁ := sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hp)).mpr
    (pow_le_pow_left₀ hm.le hu.1 2))
  rw [calibrand, max_eq_right hu.1, Real.sq_sqrt (mul_nonneg h₀ h₁)]
  field_simp

private theorem calibration_density {m t : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) (π / 2)) :
    2 * (calibrand m (1 - profile m t) * (-deriv (profile m) t)) =
      α (profile m t) + deriv (profile m) t ^ 2 - m ^ 2 * kernel m t := by
  have hy := sub_pos.mpr (profile_lt_one hm hm1 t)
  have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], ht.2⟩
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
  have hd : 0 ≤ -deriv (profile m) t := by
    rw [(profile_hasDerivAt hm hm1 _).deriv, neg_mul, neg_mul, neg_div, neg_neg]
    exact div_nonneg (mul_nonneg (mul_nonneg (by nlinarith) hc) hs) hy.le
  have hm' := (profile_mem_Icc hm.le hm1 t).2
  have hcal : calibrand m (1 - profile m t) = -deriv (profile m) t := by
    unfold calibrand
    rw [max_eq_right (by linarith only [hm'] : m ≤ 1 - profile m t),
      show 1 - (1 - profile m t) ^ 2 = α (profile m t) by unfold α; ring,
      ← profile_first_integral hm hm1, ← neg_sq (deriv (profile m) t), Real.sqrt_sq hd]
  have hkernel : kernel m t = α (profile m t) / (1 - profile m t) ^ 2 := by
    rw [profile_alpha hm.le hm1, profile_sq hm.le hm1]
    rfl
  rw [hcal, ← sq, neg_sq, hkernel, profile_first_integral hm hm1]
  ring

/-- Exact calibration constant, evaluated by traversing the known half-profile once. -/
theorem calibration_integral {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) :
    IntervalIntegrable (calibrand m) volume m 1 ∧
    4 * (∫ u in m..1, calibrand m u) = π * (1 - m) ^ 2 := by
  have hp := Real.pi_pos
  have hc := calibrand_continuous hm
  refine ⟨hc.intervalIntegrable _ _, ?_⟩
  have hs := surface_integral hm.le hm1
  have hk : (∫ t in (0 : ℝ)..π / 2, kernel m t) = π / 2 * (1 / m - 1) :=
    opening_integral m hm
  have hder (t : ℝ) : HasDerivAt (profile m) (deriv (profile m) t) t :=
    (profile_hasDerivAt hm hm1 t).differentiableAt.hasDerivAt
  have hcont : Continuous (fun t => -deriv (profile m) t) :=
    continuous_iff_continuousAt.mpr fun t => (profile_ode hm hm1 t).continuousAt.neg
  have hchange := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := π / 2)
    (f := fun t => 1 - profile m t) (f' := fun t => -deriv (profile m) t)
    (fun t _ => (hder t).const_sub 1) hcont.continuousOn hc
  rw [profile_center hm.le, profile_tip, sub_sub_cancel, sub_zero] at hchange
  have he : 2 * (∫ u in m..1, calibrand m u) =
      ∫ t in (0 : ℝ)..π / 2, α (profile m t) + deriv (profile m) t ^ 2 -
        m ^ 2 * kernel m t := by
    rw [← hchange, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le Real.pi_div_two_pos.le]
    exact fun _ ht => calibration_density hm hm1 ht
  have hi : IntervalIntegrable (fun t => m ^ 2 * kernel m t) volume 0 (π / 2) :=
    (continuous_const.mul (kernel_continuous hm)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (surface_integrable hm.le hm1) hi,
    intervalIntegral.integral_const_mul, hk] at he
  field_simp at hs
  rw [show 4 * (∫ u in m..1, calibrand m u) = 2 * (2 * ∫ u in m..1, calibrand m u) by ring, he]
  field_simp
  linarith only [hs]

private theorem ac_of_regular {y : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ y x)
    (hv : ContinuousOn (deriv y) (Icc a b)) :
    AbsolutelyContinuousOnInterval y a b := by
  obtain ⟨t, _, ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (continuous_nnNorm.comp_continuousOn hv)
  have h := Convex.lipschitzOnWith_of_nnNorm_deriv_le (C := ‖deriv y t‖₊)
    hd (fun x hx => isMaxOn_iff.mp ht x hx) (convex_Icc a b)
  rw [← uIcc_of_le hab] at h
  exact h.absolutelyContinuousOnInterval

/-- Chain rule for a continuous scalar integrand and a non-monotone AC path.
The primitive is Lipschitz on the actual compact range. -/
private theorem ac_substitution {y G : ℝ → ℝ} {a b m : ℝ}
    (hy : MapsTo y (uIcc a b) (Icc m 1))
    (hd : AbsolutelyContinuousOnInterval y a b) (hg : Continuous G) :
    (∫ x in a..b, G (y x) * deriv y x) = ∫ u in y a..y b, G u := by
  let P (u : ℝ) := ∫ t in y a..u, G t
  have hP (u : ℝ) : HasDerivAt P (G u) u := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable _ _) hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  obtain ⟨t, _, ht⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc m 1).Nonempty from ⟨y a, hy left_mem_uIcc⟩)
    (continuous_nnNorm.comp hg).continuousOn
  have hL := (convex_Icc m (1 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (C := ‖G t‖₊) (fun x _ => (hP x).hasDerivWithinAt) (fun x hx => isMaxOn_iff.mp ht x hx)
  have hcomp := hL.comp_absolutelyContinuousOnInterval hy hd
  calc
    _ = ∫ x in a..b, deriv (P ∘ y) x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hd.ae_differentiableAt] with x hx hm'
      exact ((hP (y x)).comp x (hx (uIoc_subset_uIcc hm')).hasDerivAt).deriv.symm
    _ = _ := by rw [hcomp.integral_deriv_eq_sub]; simp [P]

private theorem calibration_side {y : ℝ → ℝ} {a b m s : ℝ}
    (hab : a ≤ b) (hm : 0 < m) (hy : ∀ x ∈ Icc a b, y x ∈ Icc m 1)
    (hd : AbsolutelyContinuousOnInterval y a b)
    (hv : IntervalIntegrable (fun x => deriv y x ^ 2) volume a b) (hs : s ^ 2 = 1) :
    (2 * s) * (∫ u in y a..y b, calibrand m u) ≤
      (∫ x in a..b, 1 - y x ^ 2 + deriv y x ^ 2 - m ^ 2 * (1 / y x ^ 2 - 1)) := by
  have hc : ContinuousOn y (Icc a b) := by
    simpa only [uIcc_of_le hab] using hd.continuousOn
  have hg := calibrand_continuous hm
  have hchange := ac_substitution (m := m)
    (by rw [uIcc_of_le hab]; exact fun {_} hx => hy _ hx) hd hg
  have hi : ContinuousOn (fun x => 1 / y x ^ 2 - 1) (Icc a b) :=
    (continuousOn_const.div (hc.pow 2) (fun x hx =>
      (sq_pos_of_pos (hm.trans_le (hy x hx).1)).ne')).sub continuousOn_const
  rw [← hchange, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab
  · exact (hd.intervalIntegrable_deriv.continuousOn_mul
      (hg.comp_continuousOn hd.continuousOn)).const_mul _
  · exact (((continuousOn_const.sub (hc.pow 2)).intervalIntegrable_of_Icc hab).add hv).sub
      ((hi.intervalIntegrable_of_Icc hab).const_mul _)
  intro x hx
  have h := sq_nonneg (deriv y x - s * calibrand m (y x))
  rw [sub_sq, mul_pow, hs, calibrand_sq hm (hy x hx)] at h
  linarith only [h]

/-- The sharp inequality before minimizing over the minimum integrity m. -/
theorem calibration_bound_ac {y : ℝ → ℝ} {a b c m : ℝ}
    (hc : c ∈ Icc a b) (hm : 0 < m) (hy : ∀ x ∈ Icc a b, y x ∈ Icc m 1)
    (ha : y a = 1) (hb : y b = 1) (hmin : y c = m)
    (hd : AbsolutelyContinuousOnInterval y a b)
    (hv : IntervalIntegrable (fun x => deriv y x ^ 2) volume a b) :
    0 ≤ crackCompliance y a b ∧
      (1 - m) ^ 2 + m ^ 2 * crackCompliance y a b ≤ crackSurface y a b := by
  have hab := hc.1.trans hc.2
  have hyl : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc.2
  have hyr : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1
  have hyl' : uIcc a c ⊆ uIcc a b := by rwa [uIcc_of_le hc.1, uIcc_of_le hab]
  have hyr' : uIcc c b ⊆ uIcc a b := by rwa [uIcc_of_le hc.2, uIcc_of_le hab]
  have hleft := calibration_side (s := -1) (y := y) hc.1 hm (fun _ h => hy _ (hyl h))
    (hd.mono hyl') (hv.mono_set hyl') (by norm_num)
  have hright := calibration_side (s := 1) (y := y) hc.2 hm (fun _ h => hy _ (hyr h))
    (hd.mono hyr') (hv.mono_set hyr') (by norm_num)
  rw [ha, hmin, intervalIntegral.integral_symm (b := 1)] at hleft
  rw [hmin, hb] at hright
  have hcont : ContinuousOn y (Icc a b) := by
    simpa only [uIcc_of_le hab] using hd.continuousOn
  have hi : ContinuousOn (fun x => 1 / y x ^ 2 - 1) (Icc a b) :=
    (continuousOn_const.div (hcont.pow 2) (fun x hx =>
      (sq_pos_of_pos (hm.trans_le (hy x hx).1)).ne')).sub continuousOn_const
  have hj : IntervalIntegrable (fun x => 1 - y x ^ 2 + deriv y x ^ 2) volume a b :=
    ((continuousOn_const.sub (hcont.pow 2)).intervalIntegrable_of_Icc hab).add hv
  have hcomp : ContinuousOn (fun x => m ^ 2 * (1 / y x ^ 2 - 1)) (Icc a b) :=
    continuousOn_const.mul hi
  have hdiff := hj.sub (hcomp.intervalIntegrable_of_Icc hab)
  have h := add_le_add hleft hright
  rw [intervalIntegral.integral_add_adjacent_intervals
    (f := fun x => 1 - y x ^ 2 + deriv y x ^ 2 - m ^ 2 * (1 / y x ^ 2 - 1))
    (hdiff.mono_set hyl') (hdiff.mono_set hyr'),
    intervalIntegral.integral_sub hj
      (hcomp.intervalIntegrable_of_Icc hab), intervalIntegral.integral_const_mul] at h
  have hp := Real.pi_pos
  unfold crackCompliance crackSurface
  constructor
  · apply div_nonneg _ hp.le
    apply intervalIntegral.integral_nonneg hab
    intro x hx
    have hh := hm.trans_le (hy x hx).1
    exact sub_nonneg.mpr ((le_div_iff₀ (sq_pos_of_pos hh)).mpr (by nlinarith [(hy x hx).2]))
  · field_simp
    linarith only [h, (calibration_integral hm (hmin.ge.trans (hy c hc).2)).2]

/-- Completing the final scalar square yields an optimal lower bound at fixed compliance. -/
theorem calibration_eliminate {m S X : ℝ} (hx : 0 ≤ X) (h : (1 - m) ^ 2 + m ^ 2 * X ≤ S) :
    X / (1 + X) ≤ S := by
  rw [div_le_iff₀ (by linarith : 0 < 1 + X)]
  linarith only [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 + X),
    sq_nonneg ((1 + X) * m - 1)]

/-- Pointwise regularity variant for smooth competitors. -/
theorem calibration_bound {y : ℝ → ℝ} {a b c m : ℝ}
    (hc : c ∈ Icc a b) (hm : 0 < m) (hy : ∀ x ∈ Icc a b, y x ∈ Icc m 1)
    (ha : y a = 1) (hb : y b = 1) (hmin : y c = m)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ y x)
    (hv : ContinuousOn (deriv y) (Icc a b)) :
    0 ≤ crackCompliance y a b ∧
      (1 - m) ^ 2 + m ^ 2 * crackCompliance y a b ≤ crackSurface y a b :=
  calibration_bound_ac hc hm hy ha hb hmin (ac_of_regular (hc.1.trans hc.2) hd hv)
    ((hv.pow 2).intervalIntegrable_of_Icc (hc.1.trans hc.2))

/-- Sharp surface lower bound on absolutely continuous paths of finite Dirichlet energy. -/
theorem intact_rod_bound_ac {y : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hy : ∀ x ∈ Icc a b, y x ∈ Ioc (0 : ℝ) 1)
    (ha : y a = 1) (hb : y b = 1) (hd : AbsolutelyContinuousOnInterval y a b)
    (hv : IntervalIntegrable (fun x => deriv y x ^ 2) volume a b) :
    0 ≤ crackCompliance y a b ∧
      crackCompliance y a b / (1 + crackCompliance y a b) ≤ crackSurface y a b := by
  have hcont : ContinuousOn y (Icc a b) := by
    simpa only [uIcc_of_le hab] using hd.continuousOn
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hcont
  obtain ⟨hx, h⟩ := calibration_bound_ac hc (hy c hc).1
    (fun x h => ⟨isMinOn_iff.mp hmin x h, (hy x h).2⟩) ha hb rfl hd hv
  exact ⟨hx, calibration_eliminate hx h⟩

theorem surface_lower_bound {y : ℝ → ℝ} {a b c m : ℝ}
    (hc : c ∈ Icc a b) (hm : 0 < m) (hy : ∀ x ∈ Icc a b, y x ∈ Icc m 1)
    (ha : y a = 1) (hb : y b = 1) (hmin : y c = m)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ y x)
    (hv : ContinuousOn (deriv y) (Icc a b)) :
    crackCompliance y a b / (1 + crackCompliance y a b) ≤ crackSurface y a b := by
  obtain ⟨hx,h⟩ := calibration_bound hc hm hy ha hb hmin hd hv
  exact calibration_eliminate hx h

/-- Continuous positive integrity on a finite closed interval attains a positive minimum. -/
theorem intact_rod_bound {y : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hy : ∀ x ∈ Icc a b, y x ∈ Ioc (0 : ℝ) 1)
    (ha : y a = 1) (hb : y b = 1) (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ y x)
    (hv : ContinuousOn (deriv y) (Icc a b)) :
    0 ≤ crackCompliance y a b ∧
      crackCompliance y a b / (1 + crackCompliance y a b) ≤ crackSurface y a b := by
  have hcont : ContinuousOn y (Icc a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hcont
  obtain ⟨hx, h⟩ := calibration_bound hc (hy c hc).1
    (fun x h => ⟨isMinOn_iff.mp hmin x h, (hy x h).2⟩) ha hb rfl hd hv
  exact ⟨hx, calibration_eliminate hx h⟩

/-- Actual integrability of both unscaled densities in the positive-integrity case. -/
theorem intact_rod_integrable {y : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hy : ∀ x ∈ Icc a b, y x ∈ Ioc (0 : ℝ) 1)
    (hd : AbsolutelyContinuousOnInterval y a b)
    (hv : IntervalIntegrable (fun x => deriv y x ^ 2) volume a b) :
    IntervalIntegrable (fun x => 1 - y x ^ 2 + deriv y x ^ 2) volume a b ∧
      IntervalIntegrable (fun x => 1 / y x ^ 2 - 1) volume a b := by
  have hc : ContinuousOn y (Icc a b) := by
    simpa only [uIcc_of_le hab] using hd.continuousOn
  exact ⟨((continuousOn_const.sub (hc.pow 2)).intervalIntegrable_of_Icc hab).add hv,
    ((continuousOn_const.div (hc.pow 2) (fun x hx =>
      (sq_pos_of_pos (hy x hx).1).ne')).sub continuousOn_const).intervalIntegrable_of_Icc hab⟩

private theorem zero_side {y : ℝ → ℝ} {a b s : ℝ}
    (hab : a ≤ b) (hy : ∀ x ∈ Icc a b, y x ∈ Icc (0 : ℝ) 1)
    (hd : AbsolutelyContinuousOnInterval y a b)
    (hv : IntervalIntegrable (fun x => deriv y x ^ 2) volume a b) (hs : s ^ 2 = 1) :
    (2 * s) * (∫ u in y a..y b, Real.sqrt (1 - u ^ 2)) ≤
      (∫ x in a..b, 1 - y x ^ 2 + deriv y x ^ 2) := by
  have hc : ContinuousOn y (Icc a b) := by simpa only [uIcc_of_le hab] using hd.continuousOn
  have hg : Continuous (fun u : ℝ => Real.sqrt (1 - u ^ 2)) := by fun_prop
  have hchange := ac_substitution (m := 0)
    (by rw [uIcc_of_le hab]; exact fun {_} hx => hy _ hx) hd hg
  rw [← hchange, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab
  · exact (hd.intervalIntegrable_deriv.continuousOn_mul
      (hg.comp_continuousOn hd.continuousOn)).const_mul _
  · exact ((continuousOn_const.sub (hc.pow 2)).intervalIntegrable_of_Icc hab).add hv
  intro x hx
  have h := sq_nonneg (deriv y x - s * Real.sqrt (1 - y x ^ 2))
  have hn : 0 ≤ 1 - y x ^ 2 := by nlinarith [(hy x hx).1, (hy x hx).2]
  rw [sub_sq, mul_pow, hs, Real.sq_sqrt hn] at h
  linarith only [h]

/-- A path hitting zero integrity pays at least the full fracture energy,
without assigning any value to an infinite compliance. -/
theorem separated_rod_bound_ac {y : ℝ → ℝ} {a b c : ℝ}
    (hc : c ∈ Icc a b) (hy : ∀ x ∈ Icc a b, y x ∈ Icc (0 : ℝ) 1)
    (ha : y a = 1) (hb : y b = 1) (hzero : y c = 0)
    (hd : AbsolutelyContinuousOnInterval y a b)
    (hv : IntervalIntegrable (fun x => deriv y x ^ 2) volume a b) :
    IntervalIntegrable (fun x => 1 - y x ^ 2 + deriv y x ^ 2) volume a b ∧
      1 ≤ crackSurface y a b := by
  have hab := hc.1.trans hc.2
  have hl : uIcc a c ⊆ uIcc a b := by
    rw [uIcc_of_le hc.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right hc.2
  have hr : uIcc c b ⊆ uIcc a b := by
    rw [uIcc_of_le hc.2, uIcc_of_le hab]
    exact Icc_subset_Icc_left hc.1
  have hleft := zero_side (s := -1) (y := y) hc.1
    (fun _ h => hy _ (Icc_subset_Icc_right hc.2 h))
    (hd.mono hl) (hv.mono_set hl) (by norm_num)
  have hright := zero_side (s := 1) (y := y) hc.2
    (fun _ h => hy _ (Icc_subset_Icc_left hc.1 h))
    (hd.mono hr) (hv.mono_set hr) (by norm_num)
  rw [ha, hzero, intervalIntegral.integral_symm (b := 1)] at hleft
  rw [hzero, hb] at hright
  have hcont : ContinuousOn y (Icc a b) := by simpa only [uIcc_of_le hab] using hd.continuousOn
  have hi : IntervalIntegrable (fun x => 1 - y x ^ 2 + deriv y x ^ 2) volume a b :=
    ((continuousOn_const.sub (hcont.pow 2)).intervalIntegrable_of_Icc hab).add hv
  refine ⟨hi, ?_⟩
  have h := add_le_add hleft hright
  rw [intervalIntegral.integral_add_adjacent_intervals (hi.mono_set hl) (hi.mono_set hr)] at h
  have hnorm : 4 * (∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2)) = π := by
    have he := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun u : ℝ => Real.sqrt (1 - u ^ 2)) 1
    rw [sub_self, sub_zero] at he
    rw [← he]
    simp_rw [show ∀ d : ℝ, 1 - (1 - d) ^ 2 = 2 * d - d ^ 2 by intro d; ring]
    exact normalization
  unfold crackSurface
  rw [le_div_iff₀ Real.pi_pos]
  linarith only [h, hnorm]

end LeanPF.Wu
