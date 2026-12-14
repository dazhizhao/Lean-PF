module

public import LeanPF.Wu2018.Endpoint
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # The unique exact fixed grid for the interpolated opening

Here N counts cells on one half of the damage band. Exactness refers to
`sampled`, evaluated with prescribed traction and exact integration on the
linear interpolant. No assertion is made about a discrete equilibrium.
-/

@[expose] public section
namespace LeanPF.Wu
open Real Filter Set
open scoped Topology

/-- A single element joins the two nodal integrity values z and 1. -/
theorem one_cell_opening_exact {z : ℝ} (hz : 0 < z) : sampled 1 z = 1 - z := by
  simp [sampled, cell, invY, node, mesh, sqrt_sq hz.le]
  field_simp

theorem one_cell_derivative_exact {z : ℝ} (hz : 0 < z) :
    HasDerivAt (sampled 1) (-1) z := by
  apply ((hasDerivAt_id' z).const_sub 1).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hz] with t ht using one_cell_opening_exact ht

theorem one_cell_higher_derivatives (k : ℕ) {z : ℝ} (hz : 0 < z) :
    iteratedDeriv (k + 2) (sampled 1) z = 0 := by
  have h : deriv (sampled 1) =ᶠ[𝓝 z] fun _ => (-1 : ℝ) := by
    filter_upwards [lt_mem_nhds hz] with t ht using (one_cell_derivative_exact ht).deriv
  rw [iteratedDeriv_succ', h.iteratedDeriv_eq (k+1), iteratedDeriv_const, ite_eq_right
    (Nat.succ_ne_zero k)]

theorem fixed_grid_endpoint_lt {N : ℕ} (hN : 1 < N) :
    1 / ((N : ℝ) * sin (mesh N)) < 1 := by
  have hn : 1 < (N : ℝ) := by exact_mod_cast hN
  have h0 : 0 < (N : ℝ) := zero_lt_one.trans hn
  have ht : mesh N < π / 2 := div_lt_self pi_div_two_pos hn
  have h := Real.mul_lt_sin (x := mesh N) (div_pos pi_div_two_pos h0) ht
  rw [show 2 / π * mesh N = 1 / (N : ℝ) by unfold mesh; field_simp] at h
  have hp : 1 < (N : ℝ) * sin (mesh N) := by
    rw [mul_comm]
    exact (div_lt_iff₀ h0).mp h
  exact (div_lt_one (zero_lt_one.trans hp)).mpr hp

/-- With a fixed nonempty grid, the opening tends to one exactly for N = 1. -/
theorem fixed_grid_endpoint_iff {N : ℕ} (hN : 0 < N) :
    Tendsto (sampled N) (𝓝[>] 0) (𝓝 1) ↔ N = 1 := by
  constructor
  · intro h
    by_contra hn
    exact (fixed_grid_endpoint_lt (show 1 < N by omega)).ne
      (tendsto_nhds_unique (sampled_endpoint hN) h)
  · rintro rfl
    simpa [mesh] using sampled_endpoint hN

/-- Equality of the full graph is tested on the open physical interval only. -/
theorem fixed_grid_graph_exact_iff {N : ℕ} (hN : 0 < N) :
    (∀ z ∈ Ioo (0 : ℝ) 1, sampled N z = 1 - z) ↔ N = 1 := by
  constructor
  · intro h
    apply (fixed_grid_endpoint_iff hN).mp
    have h0 : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hl := h0.const_sub 1
    rw [sub_zero] at hl
    refine hl.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with z hz using (h z hz).symm
  · rintro rfl z hz
    exact one_cell_opening_exact hz.1

end LeanPF.Wu
