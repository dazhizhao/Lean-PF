module

public import LeanPF.Gamma.Partition

/-! Compact parameter space. The zero endpoint is a supremum of positive
cohesive costs, and the opposite endpoint retains only intact integrity. -/

@[expose] public section
namespace LeanPF.Gamma
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

variable {L E G A : ℝ}

open Classical in
noncomputable def family (E G : ℝ) (a : ℝ≥0∞) (p : State L) : ℝ≥0∞ :=
  if a = ∞ then (if ∀ᵐ x ∂rod L, p.2 x = 1 then 0 else ∞)
  else if a = 0 then ⨆ C : {C : ℝ // 0 < C}, target E G C.val p
  else target E G a.toReal p

theorem family_finite (hA : 0 < A) (p : State L) :
    family E G (ENNReal.ofReal A) p = target E G A p := by
  simp [family, (ENNReal.ofReal_pos.mpr hA).ne',
    ENNReal.toReal_ofReal hA.le]

theorem family_zero (E G : ℝ) (p : State L) :
    family E G 0 p = ⨆ C : {C : ℝ // 0 < C}, target E G C.val p := by
  simp [family]

theorem family_top (E G : ℝ) (p : State L) (hp : ∀ᵐ t ∂rod L, p.2 t = 1) :
    family E G ∞ p = 0 := by rw [family,ite_eq_left rfl,ite_eq_left hp]

end LeanPF.Gamma
