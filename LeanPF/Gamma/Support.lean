module

public import LeanPF.Gamma.Energy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The obstacle to complete separation in a short support

The free position c need not be a minimum. A single potential yields the
bound on both sides of c and controls errors in all three traces.
-/

@[expose] public section
namespace LeanPF.Gamma

open Real Set Filter MeasureTheory
open scoped Topology

variable {ρ a c d b : ℝ} {v : ℝ → ℝ}

private theorem short_sin (hρ : ρ ∈ Ioo (0 : ℝ) (π / 2)) : 0 < sin ρ :=
  sin_pos_of_pos_of_lt_pi hρ.1 (by linarith [hρ.2,pi_pos])

private theorem csc_sq (hρ : ρ ∈ Ioo (0 : ℝ) (π / 2)) :
    1 + cot ρ ^ 2 = (1 / sin ρ) ^ 2 := by
  have hp := short_sin hρ
  rw [cot_eq_cos_div_sin]
  field_simp
  linarith only [sin_sq_add_cos_sq ρ]

private noncomputable def kernel (ρ t : ℝ) := Real.sqrt (1 + cot ρ ^ 2 - t ^ 2)

private theorem kernel_continuous (ρ : ℝ) : Continuous (kernel ρ) := by unfold kernel; fun_prop

private theorem kernel_le (hρ : ρ ∈ Ioo (0 : ℝ) (π / 2)) (t : ℝ) :
    kernel ρ t ≤ 1 / sin ρ := by
  rw [kernel,csc_sq hρ]
  exact Real.sqrt_le_iff.mpr ⟨(one_div_pos.mpr (short_sin hρ)).le,sub_le_self _ (sq_nonneg _)⟩

theorem short_obstruction (hρ : ρ ∈ Ioo (0 : ℝ) (π / 2)) :
    1 < 2 * (ρ + cot ρ) / π := by
  have h := Real.lt_tan (sub_pos.mpr hρ.2) (sub_lt_self (π / 2) hρ.1)
  rw [tan_pi_div_two_sub,tan_eq_sin_div_cos,inv_div] at h
  rw [cot_eq_cos_div_sin,lt_div_iff₀ pi_pos]
  linarith

private theorem short_integral (hρ : ρ ∈ Ioo (0 : ℝ) (π / 2)) :
    4 * (∫ r in (0 : ℝ)..1, kernel ρ r) - 2 * ρ * cot ρ ^ 2 = 2 * (ρ + cot ρ) := by
  have hp := short_sin hρ
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := ρ)
    (f := fun t => sin t / sin ρ) (f' := fun t => cos t / sin ρ)
    (fun t _ => (hasDerivAt_sin t).div_const _) (by fun_prop) (kernel_continuous ρ)
  rw [sin_zero,zero_div,div_self hp.ne'] at h
  have he : (∫ r in (0 : ℝ)..1, kernel ρ r) =
      (∫ t in (0 : ℝ)..ρ, cos t ^ 2) / sin ρ ^ 2 := by
    rw [← h,← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hρ.1.le]
    intro t ht
    have ht' := Real.cos_nonneg_of_mem_Icc (x := t)
      ⟨by linarith [ht.1,pi_pos],ht.2.trans hρ.2.le⟩
    have he : (1 / sin ρ) ^ 2 - (sin t / sin ρ) ^ 2 = (cos t / sin ρ) ^ 2 := by
      field_simp
      linarith only [sin_sq_add_cos_sq t]
    dsimp only [Function.comp_apply,kernel]
    rw [csc_sq hρ,he,Real.sqrt_sq (div_nonneg ht' hp.le), ← sq,div_pow]
  rw [he, integral_cos_sq, sin_zero, mul_zero, sub_zero, sub_zero]
  rw [show cot ρ ^ 2 = (1 / sin ρ) ^ 2 - 1 by linarith only [csc_sq hρ],
    cot_eq_cos_div_sin]
  field_simp
  ring

private theorem short_substitution (hρ : ρ ∈ Ioo (0 : ℝ) (π / 2))
    (hv : AbsolutelyContinuousOnInterval v a d) :
    (∫ x in a..d, kernel ρ (v x) * deriv v x) = ∫ t in v a..v d, kernel ρ t := by
  let P (s : ℝ) := ∫ t in v a..s, kernel ρ t
  have h := kernel_continuous ρ
  have hP (r : ℝ) : HasDerivAt P (kernel ρ r) r := intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable _ _) h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have hLip := lipschitzWith_of_nnNorm_deriv_le (C := ‖1 / sin ρ‖₊)
    (show Differentiable ℝ P from fun x => (hP x).differentiableAt) (by
      intro x
      change ‖deriv P x‖ ≤ ‖1 / sin ρ‖
      rw [(hP x).deriv,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ kernel ρ x from sqrt_nonneg _)]
      exact (kernel_le hρ x).trans (le_abs_self _))
  have hcomp := hLip.comp_absolutelyContinuousOnInterval hv
  calc
    _ = ∫ x in a..d, deriv (P ∘ v) x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hv.ae_differentiableAt] with x hx hm
      exact ((hP (v x)).comp x (hx (uIoc_subset_uIcc hm)).hasDerivAt).deriv.symm
    _ = _ := by rw [hcomp.integral_deriv_eq_sub]; simp [P]

private theorem short_side {σ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) (π / 2)) (hb : 0 < b)
    (had : a ≤ d) (hr : ∀ x ∈ Icc a d, v x ∈ Icc (0 : ℝ) 1)
    (hv : AbsolutelyContinuousOnInterval v a d)
    (hi : IntervalIntegrable (fun x => (1 - v x ^ 2) / b + b * deriv v x ^ 2 +
      cot ρ ^ 2 / b) volume a d) (hσ : σ ^ 2 = 1) :
    2 * σ * (∫ r in v a..v d, kernel ρ r) ≤
      ∫ x in a..d, (1 - v x ^ 2) / b + b * deriv v x ^ 2 + cot ρ ^ 2 / b := by
  rw [← short_substitution hρ hv,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on had ((hv.intervalIntegrable_deriv.continuousOn_mul
    ((kernel_continuous ρ).comp_continuousOn hv.continuousOn)).const_mul _) hi ?_
  intro x hx
  have he : kernel ρ (v x) ^ 2 = 1 + cot ρ ^ 2 - v x ^ 2 :=
    Real.sq_sqrt (by nlinarith [(hr x hx).1,(hr x hx).2,sq_nonneg (cot ρ)])
  have h := sq_nonneg (b * deriv v x - σ * kernel ρ (v x))
  rw [sub_sq,mul_pow σ,hσ,he] at h
  field_simp
  linarith only [h]

private theorem short_tail (hρ : ρ ∈ Ioo (0 : ℝ) (π / 2)) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ r in (0 : ℝ)..1, kernel ρ r) - (1 - t + s) / sin ρ ≤
      ∫ r in s..t, kernel ρ r := by
  have hc := kernel_continuous ρ
  have h (z w : ℝ) (hzw : z ≤ w) : (∫ r in z..w, kernel ρ r) ≤ (w - z) / sin ρ := by
    have hi := intervalIntegral.integral_mono_on hzw (hc.intervalIntegrable (μ := volume) z w)
      intervalIntegrable_const (fun x _ => kernel_le hρ x)
    rw [intervalIntegral.integral_const,smul_eq_mul,← mul_div_assoc,mul_one] at hi
    exact hi
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
      (hc.intervalIntegrable t 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
      (hc.intervalIntegrable s t)]
  rw [add_div]
  have h1 := h 0 s hs.1
  rw [sub_zero] at h1
  linarith only [h1,h t 1 ht.2]

/-- The support may be shorter than the nominal 2ρb. The location c is
arbitrary, as are all three traces within the physical range. -/
theorem short_support_physical (hρ : ρ ∈ Ioo (0 : ℝ) (π / 2)) (hb : 0 < b)
    (hc : c ∈ Icc a d) (hlen : d - a ≤ 2 * ρ * b)
    (hr : ∀ x ∈ Icc a d, v x ∈ Icc (0 : ℝ) 1)
    (hv : AbsolutelyContinuousOnInterval v a d)
    (hi : IntervalIntegrable (fun x => deriv v x ^ 2) volume a d) :
    2 * (ρ + cot ρ) / π - 2 * (2 - v a - v d + 2 * v c) / (π * sin ρ) ≤
      (∫ x in a..d, (1 - v x ^ 2) / b + b * deriv v x ^ 2) / π := by
  have had := hc.1.trans hc.2
  have hl : uIcc a c ⊆ uIcc a d := by
    rw [uIcc_of_le had,uIcc_of_le hc.1]
    exact Icc_subset_Icc_right hc.2
  have hh : uIcc c d ⊆ uIcc a d := by
    rw [uIcc_of_le had,uIcc_of_le hc.2]
    exact Icc_subset_Icc_left hc.1
  have hj : IntervalIntegrable (fun x => (1 - v x ^ 2) / b + b * deriv v x ^ 2)
      volume a d :=
    (((continuousOn_const.sub (hv.continuousOn.pow 2)).div_const b).intervalIntegrable).add
      (hi.const_mul b)
  have hk : IntervalIntegrable (fun _ => cot ρ ^ 2 / b) volume a d := intervalIntegrable_const
  have h := add_le_add (short_side (σ := -1) hρ hb hc.1
    (fun x hx => hr x (Icc_subset_Icc_right hc.2 hx)) (hv.mono hl)
    ((hj.add hk).mono_set hl) (by norm_num))
    (short_side (σ := 1) hρ hb hc.2 (fun x hx => hr x (Icc_subset_Icc_left hc.1 hx))
      (hv.mono hh) ((hj.add hk).mono_set hh) (by norm_num))
  rw [intervalIntegral.integral_add_adjacent_intervals ((hj.add hk).mono_set hl)
    ((hj.add hk).mono_set hh),intervalIntegral.integral_add hj hk,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_symm (b := v a)] at h
  have hlen' : (d - a) * (cot ρ ^ 2 / b) ≤ 2 * ρ * cot ρ ^ 2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hlen (sq_nonneg (cot ρ))]
  have hp := short_sin hρ
  have hπ := Real.pi_pos
  rw [show ∀ x : ℝ, x / (π * sin ρ) = x / sin ρ / π by intro x; field_simp,← sub_div,
    div_le_div_iff_of_pos_right hπ]
  have h1 := short_tail hρ (hr c hc) (hr a (left_mem_Icc.mpr had))
  have h2 := short_tail hρ (hr c hc) (hr d (right_mem_Icc.mpr had))
  simp only [div_eq_mul_inv] at h h1 h2 hlen' ⊢
  linarith only [h,hlen',h1,h2,short_integral hρ]

theorem short_support (hρ : ρ ∈ Ioo (0 : ℝ) (π / 2))
    (hc : c ∈ Icc a d) (hlen : d - a ≤ 2 * ρ)
    (hr : ∀ x ∈ Icc a d, v x ∈ Icc (0 : ℝ) 1)
    (ha : v a = 1) (hd : v d = 1)
    (hv : AbsolutelyContinuousOnInterval v a d)
    (hi : IntervalIntegrable (fun x => deriv v x ^ 2) volume a d) :
    2 * (ρ + cot ρ) / π - 4 * v c / (π * sin ρ) ≤ LeanPF.Wu.crackSurface v a d := by
  have h := short_support_physical hρ zero_lt_one hc (by simpa using hlen) hr hv hi
  rw [ha,hd,show (2 : ℝ) - 1 - 1 = 0 by norm_num,zero_add,← mul_assoc,
    show (2 : ℝ) * 2 = 4 by norm_num] at h
  simpa [LeanPF.Wu.crackSurface] using h

theorem short_separation (hρ : ρ ∈ Ioo (0 : ℝ) (π / 2))
    (hc : c ∈ Icc a d) (hlen : d - a ≤ 2 * ρ)
    (hr : ∀ x ∈ Icc a d, v x ∈ Icc (0 : ℝ) 1)
    (ha : v a = 1) (hd : v d = 1) (hzero : v c = 0)
    (hv : AbsolutelyContinuousOnInterval v a d)
    (hi : IntervalIntegrable (fun x => deriv v x ^ 2) volume a d) :
    1 < 2 * (ρ + cot ρ) / π ∧ 2 * (ρ + cot ρ) / π ≤ LeanPF.Wu.crackSurface v a d := by
  exact ⟨short_obstruction hρ,by simpa [hzero] using short_support hρ hc hlen hr ha hd hv hi⟩

end LeanPF.Gamma
