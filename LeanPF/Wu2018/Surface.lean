module

public import LeanPF.Foundations.Integrals
public import LeanPF.Wu2018.Profile

/-!
# Surface contribution of the localized linear branch

We integrate the crack density over the symmetric band in normalized coordinates.
The zero-integrity endpoint has a cusp and is treated separately.
-/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace LeanPF.Wu

/-- At complete separation the profile reduces to `1 - sin t` on the right half-band. -/
theorem profile_zero_right {t : ℝ} (ht : t ∈ Icc (0 : ℝ) π) :
    profile 0 t = 1 - sin t := by
  unfold profile
  rw [show 1 - (1 - (0 : ℝ)^2)*cos t^2 = sin t^2 by
    linarith [sin_sq_add_cos_sq t], Real.sqrt_sq (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)]

/-- The endpoint profile has a classical derivative strictly to the right of the cusp. -/
theorem profile_zero_right_derivative {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) π) :
    HasDerivAt (profile 0) (-cos t) t := by
  refine ((hasDerivAt_sin t).const_sub 1).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact profile_zero_right (mem_Icc_of_Ioo hx)

/-- The `z = 0` center cannot satisfy the smooth center condition of a partial profile. -/
theorem profile_cusp : ¬ DifferentiableAt ℝ (profile 0) 0 := by
  intro hd
  have hp : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have hm : (0 : ℝ) ∈ Icc (-π) 0 := ⟨by linarith [pi_pos], le_rfl⟩
  have hr : HasDerivWithinAt (profile 0) (-cos 0) (Icc 0 π) 0 :=
    ((hasDerivAt_sin 0).const_sub 1).hasDerivWithinAt.congr_of_mem
      (fun _ h => profile_zero_right h) hp
  have hl : HasDerivWithinAt (profile 0) (cos 0) (Icc (-π) 0) 0 := by
    apply ((hasDerivAt_sin 0).const_add 1).hasDerivWithinAt.congr_of_mem _ hm
    intro t ht
    rw [← profile_even 0 t, profile_zero_right
      (show -t ∈ Icc (0 : ℝ) π from ⟨by linarith [ht.2], by linarith [ht.1]⟩), sin_neg]
    ring
  have her := (uniqueDiffOn_Icc pi_pos 0 hp).eq_deriv _ hr hd.hasDerivAt.hasDerivWithinAt
  have hel := (uniqueDiffOn_Icc (neg_lt_zero.mpr pi_pos) 0 hm).eq_deriv _ hl
    hd.hasDerivAt.hasDerivWithinAt
  norm_num at her hel
  linarith

/-- The first integral splits the surface density into an elementary part and the opening kernel. -/
theorem surface_density_split {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (t : ℝ) :
    α (profile z t) + deriv (profile z) t ^ 2 =
      2 * (1 - z ^ 2) * cos t ^ 2 - z ^ 2 * kernel z t := by
  rw [profile_first_integral hz hz1 t, profile_alpha hz.le hz1 t, profile_sq hz.le hz1 t]
  unfold kernel
  ring

/-- At the cusp the slope is not needed; equality off a singleton suffices. -/
theorem surface_density_zero :
    EqOn (fun t : ℝ => α (profile 0 t) + deriv (profile 0) t ^ 2)
      (fun t : ℝ => 2 * cos t ^ 2) (Ioo 0 (π / 2)) := by
  intro t ht
  have ht' : t ∈ Ioo (0 : ℝ) π := ⟨ht.1, by linarith [ht.2, pi_pos]⟩
  dsimp only
  rw [profile_alpha le_rfl zero_le_one t, (profile_zero_right_derivative ht').deriv]
  ring

/-- Integrability of both partial and complete damage profiles, including their gradient term. -/
theorem surface_integrable {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    IntervalIntegrable (fun t : ℝ => α (profile z t) + deriv (profile z) t ^ 2)
      volume 0 (π/2) := by
  rcases hz.eq_or_lt with he|h
  · subst z
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity : (0 : ℝ) ≤ π/2)]
    have hc : Continuous (fun t : ℝ => 2 * cos t ^ 2) := by fun_prop
    exact (hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      surface_density_zero.symm measurableSet_Ioo
  · simp_rw [surface_density_split h hz1]
    exact ((show Continuous (fun t => 2 * (1-z^2) * cos t ^ 2) by fun_prop).sub
      (continuous_const.mul (kernel_continuous h))).intervalIntegrable _ _

/-- The surface term divided by `Gf` equals the peak damage. This is not the entire
work of opening at intermediate states, which includes recoverable elastic energy. -/
theorem surface_integral {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    2 / π * (∫ t in (0 : ℝ)..π / 2, α (profile z t) + deriv (profile z) t ^ 2) =
      1 - z := by
  have hp := pi_pos
  rcases hz.eq_or_lt with he|h
  · subst z
    rw [intervalIntegral.integral_congr_Ioo_of_le (by positivity) surface_density_zero,
      intervalIntegral.integral_const_mul, integral_cos_sq, sin_zero, cos_pi_div_two]
    field_simp
    ring
  · have int₁ := (show Continuous (fun t => 2 * (1-z^2) * cos t ^ 2) by
      fun_prop).intervalIntegrable (μ := volume) 0 (π / 2)
    have int₂ := (show Continuous (fun t => z ^ 2 * kernel z t) from
      continuous_const.mul (kernel_continuous h)).intervalIntegrable (μ := volume) 0 (π / 2)
    simp_rw [surface_density_split h hz1]
    have op : (∫ t in (0 : ℝ)..π / 2, kernel z t) = π / 2 * (1 / z - 1) :=
      opening_integral z h
    rw [intervalIntegral.integral_sub int₁ int₂, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_sq, sin_zero, cos_pi_div_two, op]
    field_simp
    ring

/-- For a linear response with peak `F` and area `G`, accumulated work splits into
the integrated crack-surface contribution and the recoverable excess `σ w / 2`.
This uses the linear law only after it has been selected, and also covers both endpoints. -/
theorem surface_work_split {F G z : ℝ} (hF : 0 < F) (hG : 0 < G)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (∫ w in (0 : ℝ)..(2*G/F * (1-z)), F * (1 - F*w/(2*G))) =
      G * (2 / π * (∫ t in (0 : ℝ)..π / 2, α (profile z t) + deriv (profile z) t ^ 2)) +
      (F*z) * (2*G/F * (1-z)) / 2 := by
  have hlin : ∀ w : ℝ, F * (1 - F*w/(2*G)) = F - (F^2/(2*G))*w := by
    intro w
    ring
  simp_rw [hlin]
  have hi := (show Continuous (fun w : ℝ => F^2/(2*G) * w) by fun_prop).intervalIntegrable
    (μ := volume) 0 (2*G/F * (1-z))
  rw [surface_integral hz hz1,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hi,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  field_simp
  ring

end LeanPF.Wu
