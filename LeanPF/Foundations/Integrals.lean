module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Exact scalar integrals for the associated linear cohesive model

The crack-density normalization and the angular integral of the opening profile are
independent of the hypotheses used to obtain a localized solution of the field equations.
-/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace LeanPF.Wu

/-- The normalizing integral exists on the closed physical damage interval. -/
theorem normalization_integrable :
    IntervalIntegrable (fun d : ℝ => Real.sqrt (2 * d - d ^ 2)) volume 0 1 :=
  (show Continuous (fun d : ℝ => Real.sqrt (2 * d - d ^ 2)) by fun_prop).intervalIntegrable 0 1

/-- For the quadratic geometry, use the increasing substitution `d = 1 - cos t`. -/
theorem normalization : 4 * (∫ d in (0 : ℝ)..1, Real.sqrt (2 * d - d ^ 2)) = π := by
  have change := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := π / 2)
    (f := fun t => 1 - cos t) (f' := sin) (g := fun d => Real.sqrt (2 * d - d ^ 2))
    (by
      intro t _
      simpa using (hasDerivAt_cos t).const_sub 1)
    continuous_sin.continuousOn (by fun_prop)
  simp only [cos_zero, sub_self, cos_pi_div_two, sub_zero] at change
  have reduce : (∫ d in (0 : ℝ)..1, Real.sqrt (2 * d - d ^ 2)) =
      ∫ t in (0 : ℝ)..π / 2, sin t ^ 2 := by
    rw [← change]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at ht
    have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
    simp only [Function.comp_apply]
    rw [show 2 * (1 - cos t) - (1 - cos t) ^ 2 = sin t ^ 2 by
      linarith [sin_sq_add_cos_sq t], Real.sqrt_sq hs, sq]
  rw [reduce, integral_sin_sq, sin_zero, cos_pi_div_two]
  ring

/-- The denominator is positive even when the tangent parametrization is singular. -/
theorem opening_denom_pos (z t : ℝ) (hz : 0 < z) :
    0 < 1 - (1 - z ^ 2) * cos t ^ 2 := by
  have h := sin_sq_add_cos_sq t
  by_cases hc : cos t = 0
  · simp [hc]
  · nlinarith [mul_pos (sq_pos_of_pos hz) (sq_pos_of_ne_zero hc), sq_nonneg (sin t)]

/-- The angular opening density is continuous for positive residual integrity. -/
theorem opening_integrable (z : ℝ) (hz : 0 < z) :
    IntervalIntegrable (fun t : ℝ => ((1-z^2)*cos t^2)/(1-(1-z^2)*cos t^2))
      volume 0 (π / 2) := by
  have hc : Continuous (fun t : ℝ => ((1-z^2)*cos t^2)/(1-(1-z^2)*cos t^2)) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun t => (opening_denom_pos z t hz).ne')
  exact hc.intervalIntegrable _ _

/-- An interior primitive. It is deliberately not evaluated at the tangent pole. -/
theorem opening_primitive (z t : ℝ) (hz : 0 < z) (hc : cos t ≠ 0) :
    HasDerivAt (fun u => arctan (tan u / z) / z - u)
      (((1-z^2)*cos t^2)/(1-(1-z^2)*cos t^2)) t := by
  have h := ((((hasDerivAt_tan hc).div_const z).arctan).div_const z).sub (hasDerivAt_id' t)
  have he : 1 / (1 + (tan t / z) ^ 2) * (1 / cos t ^ 2 / z) / z - 1 =
      ((1-z^2)*cos t^2)/(1-(1-z^2)*cos t^2) := by
    have de : 1 - (1 - z ^ 2) * cos t ^ 2 = cos t ^ 2 * z ^ 2 + sin t ^ 2 := by
      linarith [sin_sq_add_cos_sq t]
    rw [tan_eq_sin_div_cos, de]
    have hp : 0 < cos t ^ 2 * z ^ 2 + sin t ^ 2 := by positivity
    field_simp
    linarith [sin_sq_add_cos_sq t]
  rw [← he]
  exact h

/-- The closed form of the half-band opening integral, using a one-sided endpoint limit. -/
theorem opening_integral (z : ℝ) (hz : 0 < z) :
    (∫ t in (0 : ℝ)..π / 2, ((1-z^2)*cos t^2)/(1-(1-z^2)*cos t^2)) =
      π / 2 * (1/z - 1) := by
  have ha : Tendsto (fun t => arctan (tan t / z) / z - t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc := (opening_primitive z 0 hz (by simp)).continuousAt
    simpa using hc.continuousWithinAt (s := Ioi 0) |>.tendsto
  have hb : Tendsto (fun t => arctan (tan t / z) / z - t) (𝓝[<] (π/2))
      (𝓝 ((π/2)/z - π/2)) :=
    (((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_tan_pi_div_two.atTop_div_const hz)).div_const z).sub nhdsWithin_le_nhds
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by positivity : (0 : ℝ) < π / 2)
    (fun t ht => opening_primitive z t hz
      (cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩).ne')
    (opening_integrable z hz) ha hb
  rw [h]
  ring

/-- Integrable half-line Lorentzian and its area for a positive scale. -/
theorem lorentzian_area (z : ℝ) (hz : 0 < z) :
    IntegrableOn (fun q => 1 / (q ^ 2 + z ^ 2)) (Ioi (0 : ℝ)) ∧
    (∫ q in Ioi (0 : ℝ), 1 / (q ^ 2 + z ^ 2)) = (π / 2) / z := by
  have hd : ∀ q ∈ Ici (0 : ℝ), HasDerivAt (fun x => arctan (x / z) / z)
      (1 / (q ^ 2 + z ^ 2)) q := by
    intro q _
    have h := (((hasDerivAt_id' q).div_const z).arctan).div_const z
    rw [show 1 / (q ^ 2 + z ^ 2) = 1 / (1 + (q / z) ^ 2) * (1 / z) / z by
      field_simp
      ring]
    exact h
  have hp : ∀ q ∈ Ioi (0 : ℝ), 0 ≤ 1 / (q ^ 2 + z ^ 2) := by intros; positivity
  have hl : Tendsto (fun q => arctan (q / z) / z) atTop (𝓝 ((π / 2) / z)) :=
    ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const hz)).div_const z
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl, ?_⟩
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl

/-- Independent half-line calculation, with absolute integrability of both summands. -/
theorem opening_improper (z : ℝ) (hz : 0 < z) :
    IntegrableOn (fun q => 1 / (q ^ 2 + z ^ 2) - 1 / (q ^ 2 + 1)) (Ioi (0 : ℝ)) ∧
    (∫ q in Ioi (0 : ℝ), 1 / (q ^ 2 + z ^ 2) - 1 / (q ^ 2 + 1)) = π / 2 * (1/z - 1) := by
  obtain ⟨hi, he⟩ := lorentzian_area z hz
  have h₁ : IntegrableOn (fun q => 1 / (q ^ 2 + 1)) (Ioi (0 : ℝ)) ∧
      (∫ q in Ioi (0 : ℝ), 1 / (q ^ 2 + 1)) = π / 2 := by
    simpa using lorentzian_area 1 one_pos
  refine ⟨hi.sub h₁.1, ?_⟩
  rw [integral_sub hi h₁.1, he, h₁.2]
  ring

/-- The two definite integrals agree, without assigning a value to the tangent at its pole. -/
theorem opening_change_of_variables (z : ℝ) (hz : 0 < z) :
    (∫ t in (0 : ℝ)..π / 2, ((1-z^2)*cos t^2)/(1-(1-z^2)*cos t^2)) =
      ∫ q in Ioi (0 : ℝ), 1 / (q ^ 2 + z ^ 2) - 1 / (q ^ 2 + 1) :=
  (opening_integral z hz).trans (opening_improper z hz).2.symm

/-- As the peak damage tends to zero, the opening integral vanishes continuously. -/
theorem opening_tendsto_one :
    Tendsto (fun z : ℝ => ∫ t in (0 : ℝ)..π / 2,
      ((1-z^2)*cos t^2)/(1-(1-z^2)*cos t^2)) (𝓝 1) (𝓝 0) := by
  have hc : ContinuousAt (fun z : ℝ => π / 2 * (1/z - 1)) 1 := by fun_prop (disch := norm_num)
  have h : Tendsto (fun z : ℝ => π / 2 * (1/z - 1)) (𝓝 1) (𝓝 0) := by simpa using hc.tendsto
  refine h.congr' ?_
  filter_upwards [lt_mem_nhds one_pos] with z hz using (opening_integral z hz).symm

/-- Divergence of the opening integral as the residual integrity tends to zero. -/
theorem opening_tendsto_atTop :
    Tendsto (fun z : ℝ => ∫ t in (0 : ℝ)..π / 2,
      ((1-z^2)*cos t^2)/(1-(1-z^2)*cos t^2)) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun z : ℝ => 1/z - 1) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (b+1))] with z hz
    rw [one_div]
    linarith
  refine (h.const_mul_atTop (by positivity : (0 : ℝ) < π/2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz using (opening_integral z hz).symm

/-- The stress-weighted limit is finite although the bare integral diverges. -/
theorem weighted_opening_tendsto :
    Tendsto (fun z : ℝ => z * ∫ t in (0 : ℝ)..π / 2,
      ((1-z^2)*cos t^2)/(1-(1-z^2)*cos t^2)) (𝓝[>] 0) (𝓝 (π/2)) := by
  have h : Tendsto (fun z : ℝ => π / 2 * (1 - z)) (𝓝[>] 0) (𝓝 (π/2)) := by
    simpa using (show Continuous (fun z : ℝ => π / 2 * (1-z)) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 0 < z at hz
  rw [opening_integral z hz]
  field_simp

/-- At full damage the density fails to be integrable, even ignoring its value at the origin. -/
theorem opening_not_integrable_at_zero :
    ¬ IntervalIntegrable (fun t : ℝ => cos t ^ 2 / (1 - cos t ^ 2)) volume 0 (π/2) := by
  intro hi
  have large := opening_tendsto_atTop.eventually
    (eventually_gt_atTop (∫ t in (0 : ℝ)..π / 2, cos t ^ 2 / (1 - cos t ^ 2)))
  have hpos : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  obtain ⟨z, hz, hl⟩ := (hpos.and large).exists
  apply hl.not_ge
  apply intervalIntegral.integral_mono_on_of_le_Ioo (by positivity) (opening_integrable z hz) hi
  intro t ht
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
  have hden : 0 < 1 - cos t ^ 2 := by linarith [sin_sq_add_cos_sq t, sq_pos_of_pos hs]
  rw [div_le_div_iff₀ (opening_denom_pos z t hz) hden]
  nlinarith [mul_nonneg (sq_nonneg z) (sq_nonneg (cos t))]

/-- Angular factor in the inelastic strain. Its physical use requires `z > 0`. -/
@[expose] noncomputable def kernel (z t : ℝ) : ℝ :=
  ((1 - z ^ 2) * cos t ^ 2) / (1 - (1 - z ^ 2) * cos t ^ 2)

theorem kernel_continuous {z : ℝ} (hz : 0 < z) : Continuous (kernel z) := by
  unfold kernel
  exact Continuous.div (by fun_prop) (by fun_prop) (fun t => (opening_denom_pos z t hz).ne')

/-- Integrability on the physical half-band of width `b * π / 2`. -/
theorem scaled_integrable {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    IntervalIntegrable (fun x : ℝ => kernel z (x / b)) volume 0 (b * (π / 2)) := by
  have hc : Continuous (fun x : ℝ => kernel z (x / b)) :=
    (kernel_continuous hz).comp (continuous_id.div_const b)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (mul_pos hb (half_pos pi_pos)).le]
  exact hc.continuousOn.integrableOn_Icc

/-- Restoring physical length multiplies the angular opening integral by `b`. -/
theorem scaled_integral {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    (∫ x in (0 : ℝ)..b * (π / 2), kernel z (x / b)) = b * (π / 2 * (1 / z - 1)) := by
  rw [intervalIntegral.integral_comp_div (kernel z) hb.ne', zero_div, mul_div_cancel_left₀ _ hb.ne',
    smul_eq_mul]
  exact congrArg (b * ·) (opening_integral z hz)

end LeanPF.Wu
