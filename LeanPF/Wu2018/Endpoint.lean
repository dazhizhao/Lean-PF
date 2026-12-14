module

public import LeanPF.Wu2018.GridLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The singular central cell survives refinement if full fracture is taken first -/

@[expose] public section
namespace LeanPF.Wu
open Real Filter Set
open scoped Topology

private theorem node_sin {N i : ℕ} (hi : 0 < i) (h : i ≤ N) : 0 < sin (node N i) := by
  have hn := hi.trans_le h
  have H : 0 < mesh N := div_pos pi_div_two_pos (by positivity)
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos (by positivity) H
  have hlast : node N N = π/2 := by unfold node mesh; field_simp
  have hle : node N i ≤ node N N :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) H.le
  exact hle.trans_lt (hlast.trans_lt (half_lt_self pi_pos))

private theorem regular_node {N i : ℕ} (hi : 0 < i) (h : i ≤ N) :
    Tendsto (fun z => invY z (node N i)) (𝓝[>] 0) (𝓝 (1 / sin (node N i))) := by
  have hs := node_sin hi h
  have eq : 1 - (1 - (0 : ℝ)^2)*cos (node N i)^2 = sin (node N i)^2 := by
    linarith [sin_sq_add_cos_sq (node N i)]
  have hc : ContinuousAt (fun z => invY z (node N i)) 0 := by
    unfold invY
    exact continuousAt_const.div (by fun_prop)
      (by rw [eq, sqrt_sq hs.le]; exact hs.ne')
  simpa only [invY,eq,sqrt_sq hs.le] using
    (hc.continuousWithinAt (s := Ioi 0)).tendsto

/-- Limit after taking z to zero from above on a fixed, nonempty uniform grid. -/
theorem sampled_endpoint {N : ℕ} (hn : 0 < N) :
    Tendsto (sampled N) (𝓝[>] 0) (𝓝 (1 / (N * sin (mesh N)))) := by
  have hz : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have central : Tendsto (cell N 0) (𝓝[>] 0) (𝓝 (1 / sin (mesh N))) := by
    have lim := (regular_node (by decide : 0 < 1) hn).sub hz
    simp only [node, Nat.cast_one, one_mul, sub_zero] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with z h
    have hp : 0 < z := h
    have eq : invY z (node N 0) = 1/z := by
      simp [invY,node,sqrt_sq hp.le]
    rw [cell,eq,Nat.zero_add,show node N 1 = mesh N by simp [node]]
    field_simp
  have tail : Tendsto (fun z => ∑ i ∈ Finset.range (N-1), cell N (i+1) z)
      (𝓝[>] 0) (𝓝 (∑ _i ∈ Finset.range (N-1), (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro i hi
    have h := Finset.mem_range.mp hi
    have h1 := regular_node (Nat.succ_pos i) (show i+1 ≤ N by omega)
    have h2 := regular_node (Nat.succ_pos (i+1)) (show i+1+1 ≤ N by omega)
    simpa only [zero_mul] using! hz.mul ((h1.mul h2).sub (tendsto_const_nhds (x := (1 : ℝ))))
  have lim := (tail.add central).div_const (N : ℝ)
  rw [Finset.sum_const_zero,zero_add] at lim
  have eq : (1 : ℝ) / (N * sin (mesh N)) = 1 / sin (mesh N) / N := by
    ring
  rw [eq]
  apply lim.congr
  intro z
  unfold sampled
  rw [← Finset.sum_range_succ' (fun i => cell N i z),Nat.sub_add_cancel hn]

/-- Asymptotic endpoint deficit for interpolation with exact cell integration. -/
theorem endpoint_refinement :
    Tendsto (fun N : ℕ => 1 / ((N : ℝ)*sin (mesh N))) atTop (𝓝 (2 / π)) := by
  have hH : Tendsto mesh atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := (Real.continuous_sinc.tendsto 0).comp hH
  rw [Real.sinc_zero] at ht
  have hl := (tendsto_const_nhds (x := (2 : ℝ) / π)).div ht one_ne_zero
  rw [div_one] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hp : 0 < mesh n := div_pos pi_div_two_pos (by positivity)
  change (2 / π) / sinc (mesh n) = 1 / ((n : ℝ) * sin (mesh n))
  rw [Real.sinc_of_ne_zero hp.ne', div_div_eq_mul_div]
  have hs : 0 < sin (mesh n) := by
    simpa [node] using node_sin (by decide : 0 < 1) hn
  field_simp
  unfold mesh
  field_simp

/-- The order of opening the crack and refining the interpolant matters.
Inner limits exist on the corresponding punctured domains. -/
theorem noncommuting :
    Tendsto (fun N : ℕ => limUnder (𝓝[>] 0) (sampled N)) atTop (𝓝 (2/π)) ∧
    Tendsto (fun z => limUnder atTop (fun N : ℕ => sampled N z)) (𝓝[>] 0) (𝓝 1) ∧
    2/π < 1 := by
  refine ⟨endpoint_refinement.congr' ?_,?_,?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (sampled_endpoint hn).limUnder_eq.symm
  · have hz : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
    rw [sub_zero] at hl
    apply hl.congr'
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with z h
    exact (sampled_tendsto z h.1 h.2).limUnder_eq.symm
  · rw [div_lt_one pi_pos]
    have h := Real.sin_lt pi_div_two_pos
    rw [sin_pi_div_two] at h
    linarith

/-- A sufficient joint resolution criterion for the interpolation observable. -/
theorem joint_refinement {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝[>] 0))
    (hnz : Tendsto (fun n : ℕ => (n : ℝ) * z n) atTop atTop) :
    Tendsto (fun n : ℕ => sampled n (z n)) atTop (𝓝 1) := by
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub (hz.mono_right nhdsWithin_le_nhds)
  rw [sub_zero] at hl
  have hb : Tendsto (fun n : ℕ => 1 / ((n : ℝ)*z n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnz
  have hbound : ∀ᶠ n in atTop, |sampled n (z n) - (1-z n)| ≤ 1/((n : ℝ)*z n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hz.eventually
      (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))] with n hn h
    apply (sampled_error (z n) h.1 h.2 n hn).trans
    rw [show 1 / ((n : ℝ)*z n) = (1 / z n) / n by ring]
    exact div_le_div_of_nonneg_right (sub_le_self _ h.1.le) (by positivity)
  have ha := hl.sub hb
  have hc := hl.add hb
  rw [sub_zero] at ha
  rw [add_zero] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hc ?_ ?_
  · filter_upwards [hbound] with n h
    linarith [(abs_le.mp h).1]
  · filter_upwards [hbound] with n h
    linarith [(abs_le.mp h).2]

end LeanPF.Wu
