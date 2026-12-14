module

public import LeanPF.Gamma.Probe
public import LeanPF.Gamma.ScaleSpace

/-! # Identifiability on the extended parameter space from a single jump family -/

@[expose] public section
namespace LeanPF.Gamma
open MeasureTheory
open scoped ENNReal

variable {L E G : ℝ}

theorem family_separate (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    {a b : ℝ≥0∞} (hab : a < b) :
    ∃ r : ℝ, 0 < r ∧ family E G b (jumpState L r) < family E G a (jumpState L r) := by
  have ha := (hab.trans_le le_top).ne
  have hb : b ≠ 0 := (bot_le.trans_lt hab).ne'
  by_cases hb' : b = ∞
  · subst b
    refine ⟨1, one_pos, ?_⟩
    rw [family_top E G _ (jump_intact _ _)]
    by_cases ha' : a = 0
    · subst a
      rw [family_zero, jump_supremum hL hE hG one_pos]
      exact ENNReal.ofReal_pos.mpr hG
    rw [family, ite_eq_right ha, ite_eq_right ha']
    exact jump_positive hL hE hG (ENNReal.toReal_pos ha' ha) one_pos
  have hp := ENNReal.toReal_pos hb hb'
  by_cases ha' : a = 0
  · subst a
    obtain ⟨r, hr, h⟩ := distinguish_brittle hL hE hG hp
    refine ⟨r,hr,?_⟩
    rw [family_zero, family, ite_eq_right hb', ite_eq_right hb]
    exact h
  have ht : a.toReal < b.toReal := by
    by_contra! h
    have hl := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_toReal hb', ENNReal.ofReal_toReal ha] at hl
    exact hab.not_ge hl
  obtain ⟨r,hr,h⟩ := distinguish_scales hL hE hG (ENNReal.toReal_pos ha' ha) ht
  refine ⟨r, hr, ?_⟩
  simpa only [family, ite_eq_right ha, ite_eq_right ha', ite_eq_right hb,
    ite_eq_right hb'] using h

theorem family_injective (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) :
    Function.Injective (fun a : ℝ≥0∞ => family E G a (L := L)) := by
  intro a b h
  change family E G a (L := L) = family E G b at h
  rcases lt_trichotomy a b with hlt | he | hgt
  · obtain ⟨r,_,hr⟩ := family_separate hL hE hG hlt
    exact (hr.ne (congrFun h.symm (jumpState L r))).elim
  · exact he
  obtain ⟨r,_,hr⟩ := family_separate hL hE hG hgt
  exact (hr.ne (congrFun h (jumpState L r))).elim

end LeanPF.Gamma
