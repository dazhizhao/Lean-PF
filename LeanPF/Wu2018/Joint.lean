module

public import LeanPF.Wu2018.Slope

/-! Joint convergence and the fixed-mesh derivative of the interpolated opening. -/

@[expose] public section
namespace LeanPF.Wu
open Real Set Filter
open scoped Topology

variable {z : ℕ → ℝ}

theorem phase_ratio_zero (hr : Tendsto (fun n : ℕ => (n : ℝ) * z n) atTop atTop) :
    Tendsto (fun n => ratioSq n (z n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) * sin (mesh n)) atTop (𝓝 (π / 2)) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).div endpoint_refinement (by positivity)
    simpa only [Pi.div_def,one_div,inv_inv,inv_div] using ht
  have t := (h.div_atTop hr).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [ratioSq, mul_div_mul_left _ _ (by positivity : (n : ℝ) ≠ 0)]

theorem slope_limit (hz : Tendsto z atTop (𝓝[>] 0))
    (hr : Tendsto (fun n : ℕ => (n : ℝ) * z n) atTop atTop) :
    Tendsto (fun n => scaledSlope n (z n)) atTop (𝓝 (1/8)) := by
  have h := hz.mono_right nhdsWithin_le_nhds
  have hw := (joint_refinement hz hr).add h
  rw [add_zero] at hw
  have hl := hw.div_const 8
  have hu := hw.mul (((h.pow 2).const_mul 2).add ((phase_ratio_zero hr).const_mul 3))
  norm_num at hu
  have up := hl.add hu
  have lo := hl.sub hu
  rw [add_zero] at up
  rw [sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop (0 : ℕ),hz.eventually (Ioo_mem_nhdsGT zero_lt_one)]
      with n hn hzn <;>
    have hb := abs_le.mp (slope_certificate hn hzn.1 hzn.2.le) <;>
    linarith

/-- This is a partial derivative, evaluated on any resolved moving path. -/
theorem slope_asymptotic (hz : Tendsto z atTop (𝓝[>] 0))
    (hr : Tendsto (fun n : ℕ => (n : ℝ) * z n) atTop atTop) :
    Tendsto (fun n => (deriv (sampled n) (z n) + 1) / (mesh n ^ 2 / z n ^ 3))
      atTop (𝓝 (1/8)) := by
  have hH : Tendsto mesh atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := (continuous_sinc.tendsto 0).comp hH
  rw [sinc_zero] at ht
  have h := (slope_limit hz hr).mul (ht.pow 2)
  rw [one_pow, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ),hz.eventually self_mem_nhdsWithin] with n hn hp
  change 0 < z n at hp
  have h0 := mesh_sin_pos hn
  have hm : 0 < mesh n := div_pos pi_div_two_pos (by positivity)
  simp only [Function.comp_apply,scaledSlope,ratioSq,sinc_of_ne_zero hm.ne']
  field_simp

theorem resolved_of_cubic {B : ℝ} (hz : Tendsto z atTop (𝓝[>] 0))
    (hr : Tendsto (fun n => mesh n ^ 2 / z n ^ 3) atTop (𝓝 B)) :
    Tendsto (fun n : ℕ => (n : ℝ) * z n) atTop atTop := by
  have h := (hr.mul (hz.mono_right nhdsWithin_le_nhds)).sqrt
  rw [mul_zero,Real.sqrt_zero] at h
  have ht : Tendsto (fun n => mesh n / z n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h.congr' ?_,?_⟩ <;>
      filter_upwards [eventually_gt_atTop (0 : ℕ),hz.eventually self_mem_nhdsWithin]
        with n hn hp
    · change 0 < z n at hp
      have hm : 0 < mesh n := div_pos pi_div_two_pos (by positivity)
      change √(mesh n ^ 2 / z n ^ 3 * z n) = _
      rw [show mesh n ^ 2 / z n ^ 3 * z n = (mesh n / z n)^2 by field_simp,
        Real.sqrt_sq (by positivity)]
    · exact div_pos (div_pos pi_div_two_pos (by positivity)) hp
  apply ((tendsto_const_nhds (x := π/2)).pos_mul_atTop pi_div_two_pos
    (tendsto_inv_nhdsGT_zero.comp ht)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ),hz.eventually self_mem_nhdsWithin] with n hn hp
  change 0 < z n at hp
  simp only [Function.comp_apply, mesh]
  field_simp

/-- State and slope jointly converge iff H²/z³ tends to zero. -/
theorem joint_slope_iff (hz : Tendsto z atTop (𝓝[>] 0)) :
    (Tendsto (fun n => sampled n (z n)) atTop (𝓝 1) ∧
     Tendsto (fun n => deriv (sampled n) (z n)) atTop (𝓝 (-1))) ↔
     Tendsto (fun n => mesh n ^ 2 / z n ^ 3) atTop (𝓝 0) := by
  constructor
  · rintro ⟨hw,hd⟩
    have hs := slope_asymptotic hz (resolution_necessary hz hw)
    have hc := (hd.add_const 1).div hs (by norm_num)
    rw [neg_add_cancel,zero_div] at hc
    apply hc.congr'
    filter_upwards [hs.eventually (isOpen_ne.mem_nhds (by norm_num : (1:ℝ)/8 ≠ 0))]
      with n hn
    dsimp at hn ⊢
    have h := (div_ne_zero_iff.mp hn).1
    rw [div_div_eq_mul_div]
    field_simp
  · intro hr
    have hn := resolved_of_cubic hz hr
    refine ⟨joint_refinement hz hn, ?_⟩
    have h := ((slope_asymptotic hz hn).mul hr).sub_const 1
    rw [mul_zero,zero_sub] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ),hz.eventually self_mem_nhdsWithin] with n hn' hp
    change 0 < z n at hp
    have hm : 0 < mesh n := div_pos pi_div_two_pos (by positivity)
    rw [div_mul_cancel₀ _ (by positivity),add_sub_cancel_right]

/-- Finite critical-scale bias, without identifying the path with a derivative. -/
theorem critical_slope {B : ℝ} (hz : Tendsto z atTop (𝓝[>] 0))
    (hr : Tendsto (fun n => mesh n ^ 2 / z n ^ 3) atTop (𝓝 B)) :
    Tendsto (fun n => deriv (sampled n) (z n)) atTop (𝓝 (B / 8 - 1)) := by
  have h := ((slope_asymptotic hz (resolved_of_cubic hz hr)).mul hr).sub_const 1
  rw [show (1:ℝ)/8 * B = B/8 by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), hz.eventually self_mem_nhdsWithin] with n hn hp
  change 0 < z n at hp
  have hm : 0 < mesh n := div_pos pi_div_two_pos (by positivity)
  rw [div_mul_cancel₀ _ (by positivity),add_sub_cancel_right]

end LeanPF.Wu
