module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Polynomial crack geometry on the damage interval -/

@[expose] public section

namespace LeanPF

/-- Polynomial extension to ℝ. Physical damage lies in [0, 1]. -/
noncomputable def α (d : ℝ) : ℝ := 2 * d - d^2

theorem alpha_zero : α 0 = 0 := by norm_num [α]

theorem alpha_one : α 1 = 1 := by norm_num [α]

/-- Factor the difference so both signs follow from the interval bounds. -/
theorem alpha_monotoneOn : MonotoneOn α (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have h₁ : 0 ≤ y - x := sub_nonneg.mpr hxy
  have h₂ : 0 ≤ 2 - x - y := by linarith [hx.2, hy.2]
  apply sub_nonneg.mp
  rw [show α y - α x = (y - x) * (2 - x - y) by unfold α; ring]
  exact mul_nonneg h₁ h₂

theorem alpha_mem_Icc {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    α d ∈ Set.Icc (0 : ℝ) 1 := by
  have h₀ := alpha_monotoneOn (Set.left_mem_Icc.mpr zero_le_one) hd hd.1
  have h₁ := alpha_monotoneOn hd (Set.right_mem_Icc.mpr zero_le_one) hd.2
  exact ⟨alpha_zero ▸ h₀, alpha_one ▸ h₁⟩

theorem alpha_hasDerivAt (d : ℝ) : HasDerivAt α (2 * (1 - d)) d := by
  have h := ((hasDerivAt_id' d).const_mul 2).sub (hasDerivAt_pow 2 d)
  norm_num at h
  rw [show 2 * (1 - d) = 2 - 2 * d by ring]
  exact h

end LeanPF
