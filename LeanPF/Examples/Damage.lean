module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

/-! # Bounds for a discrete damage update -/

@[expose] public section

namespace LeanPF

/-- Discrete irreversibility enforced by a maximum with the previous damage. -/
noncomputable def updateDamage (old trial : ℝ) : ℝ := max old trial

theorem damage_irreversible (old trial : ℝ) : old ≤ updateDamage old trial :=
  le_max_left old trial

theorem updateDamage_mem_Icc {old trial : ℝ}
    (ho : old ∈ Set.Icc (0 : ℝ) 1) (ht : trial ∈ Set.Icc (0 : ℝ) 1) :
    updateDamage old trial ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ho.1.trans (damage_irreversible old trial), max_le ho.2 ht.2⟩

end LeanPF
