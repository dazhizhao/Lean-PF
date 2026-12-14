module

public import LeanPF.Wu2018.Joint
public import LeanPF.Wu2018.BranchSensitivity

/-! Moving observations at fixed load for each derivative; phase-fitted reconstruction. -/

@[expose] public section
namespace LeanPF.Wu
open Real Filter Set
open scoped Topology

/-- Element primitive differences, including the first and last element. -/
noncomputable def fitted (N : ℕ) (z : ℝ) :=
  2/π * ∑ i ∈ Finset.range N, (stepAngle N z i - mesh N * z)

theorem fitted_exact {N : ℕ} (hn : 0 < N) (z : ℝ) : fitted N z = 1-z := by
  unfold fitted stepAngle
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub,angle_last hn,angle_first,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mesh]
  field_simp
  ring

theorem fitted_slope {N : ℕ} (hn : 0 < N) (z : ℝ) :
    HasDerivAt (fitted N) (-1) z := by
  rw [show fitted N = fun t => 1 - t from funext (fitted_exact hn)]
  exact (hasDerivAt_id' z).const_sub 1

/-- The critical path in the displacement experiment. -/
noncomputable def critical (n : ℕ) := mesh n ^ ((2:ℝ)/3)

theorem critical_path :
    Tendsto critical atTop (𝓝[>] 0) ∧
      Tendsto (fun n => mesh n ^ 2 / critical n ^ 3) atTop (𝓝 1) := by
  have hH : Tendsto mesh atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hp (n : ℕ) (hn : 0 < n) : 0 < mesh n := div_pos pi_div_two_pos (by positivity)
  constructor
  · have h := hH.rpow_const (p := (2:ℝ)/3) (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num : (2:ℝ)/3 ≠ 0)] at h
    refine tendsto_nhdsWithin_iff.mpr ⟨h,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact Real.rpow_pos_of_pos (hp n hn) _
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    unfold critical
    rw [← Real.rpow_mul_natCast (hp n hn).le,show (2:ℝ)/3 * (↑(3:ℕ):ℝ) = 2 by norm_num,
      Real.rpow_two,div_self (pow_ne_zero _ (hp n hn).ne')]

/-- At the critical path, displacement is held constant during the g derivative. -/
theorem moving_material {z : ℕ → ℝ} {B l : ℝ} (hz : Tendsto z atTop (𝓝[>] 0))
    (hr : Tendsto (fun n => mesh n ^ 2 / z n ^ 3) atTop (𝓝 B))
    (hne : l + (B / 8 - 1) ≠ 0) :
    Tendsto (fun n => sampledLoad n l 1 (z n)) atTop (𝓝 1) ∧
    Tendsto (fun n => -sampled n (z n)/(l + deriv (sampled n) (z n))) atTop
      (𝓝 (-1/(l+(B/8-1)))) ∧
    ∀ᶠ n in atTop, ∃ Z : ℝ → ℝ, Z 1 = z n ∧
      MaterialBranch n l (sampledLoad n l 1 (z n)) Z := by
  have hv := joint_refinement hz (resolved_of_cubic hz hr)
  have hd := (critical_slope hz hr).const_add l
  have hu := ((hz.mono_right nhdsWithin_le_nhds).const_mul l).add hv
  rw [mul_zero,zero_add] at hu
  refine ⟨by simpa only [sampledLoad,one_mul] using hu, hv.neg.div hd hne,?_⟩
  filter_upwards [hz.eventually (Ioo_mem_nhdsGT zero_lt_one),
    hv.eventually (isOpen_ne.mem_nhds one_ne_zero),hd.eventually (isOpen_ne.mem_nhds hne)]
    with n hn hw hs
  obtain ⟨Z,hZ,hR,hD⟩ := material_inverse (N := n) (l := l) (g := 1) hn rfl hw
    (by simpa only [one_mul] using hs)
  refine ⟨Z,hZ,hR,?_⟩
  rw [hZ]
  simpa only [one_mul] using hD

/-- λ=19/20. The continuous sensitivity tends to +20 at these loads. -/
theorem negative_bias :
    Tendsto (fun n => -sampled n (critical n) / (19/20 + deriv (sampled n) (critical n)))
      atTop (𝓝 (-40/3)) := by
  have h := (moving_material critical_path.1 critical_path.2
    (l := 19/20) (by norm_num)).2.1
  convert h using 2
  norm_num

end LeanPF.Wu
