module

public import LeanPF.Wu2018.Response
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # Exact integration on the P1 interpolant: the endpoint-first limit -/

@[expose] public section
namespace LeanPF.Wu
open Real Set Filter
open scoped Topology

noncomputable def mesh (N : ℕ) : ℝ := (π / 2) / (N : ℝ)
noncomputable def node (N i : ℕ) : ℝ := (i : ℝ) * mesh N
noncomputable def invY (z t : ℝ) := 1 / Real.sqrt (1 - (1 - z^2)*cos t^2)
noncomputable def cell (N i : ℕ) (z : ℝ) :=
  z * (invY z (node N i)*invY z (node N (i+1)) - 1)

/-- Exact integration of the reciprocal square of piecewise affine y=1-d,
at prescribed continuum stress ratio z. This is not a Galerkin equilibrium. -/
noncomputable def sampled (N : ℕ) (z : ℝ) :=
  (∑ i ∈ Finset.range N, cell N i z) / (N : ℝ)

end LeanPF.Wu
