module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Stress and stored energy in one dimension -/

@[expose] public section

namespace LeanPF

/-- Scalar linear elasticity in tension, with the tensile-positive sign convention. -/
theorem stress_pos {E ε σ : ℝ} (hE : 0 < E) (hε : 0 < ε) (law : σ = E * ε) :
    0 < σ := by
  rw [law]
  exact mul_pos hE hε

/-- Energy per unit volume at fixed Young's modulus E. -/
noncomputable def strainEnergy (E ε : ℝ) : ℝ := (1 / 2) * E * ε^2

theorem strainEnergy_nonneg {E : ℝ} (hE : 0 < E) (ε : ℝ) :
    0 ≤ strainEnergy E ε :=
  mul_nonneg (mul_nonneg (by norm_num) hE.le) (sq_nonneg ε)

/-- The polynomial identity holds for all real E, including E = 0. -/
theorem strainEnergy_hasDerivAt (E ε : ℝ) :
    HasDerivAt (strainEnergy E) (E * ε) ε := by
  have h := (hasDerivAt_pow 2 ε).const_mul ((1 / 2 : ℝ) * E)
  norm_num at h
  rw [show E * ε = 1 / 2 * E * (2 * ε) by ring]
  exact h

end LeanPF
