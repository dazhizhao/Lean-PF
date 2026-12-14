module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # Square of a real sum -/

@[expose] public section

namespace LeanPF

theorem square_add (a b : ℝ) : (a + b)^2 = a^2 + 2*a*b + b^2 := by
  ring

end LeanPF
