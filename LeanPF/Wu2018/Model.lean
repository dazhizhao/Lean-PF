module

public import LeanPF.Examples.PhaseField
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp

/-! # W18 (2.23), (2.27), (2.37)–(2.39), with W24 (4.32) notation -/

@[expose] public section
open Real Set
namespace LeanPF.Wu

/-- Young's modulus and work of separation stay fixed in a scale comparison. -/
structure Material where
  E : ℝ
  G : ℝ
  Epos : 0 < E
  Gpos : 0 < G

noncomputable def lch (M : Material) (f : ℝ) := M.E * M.G / f^2
noncomputable def calibrated (M : Material) (f b : ℝ) := 2 * lch M f / (π * b)
noncomputable def strength (M : Material) (b A : ℝ) := √(2 * M.E * M.G / (π * (b*A)))
noncomputable def omega (A d : ℝ) := (1-d)^2 / ((1-d)^2 + A * α d)

/-- Excess compliance. The mechanics interpretation requires d < 1. -/
noncomputable def phi (A d : ℝ) := A * α d / (1-d)^2

theorem convention (A d : ℝ) :
    omega A d = (1-d)^2 / ((1-d)^2 + (2*A)*d*(1-d/2)) := by
  unfold omega α
  ring_nf

theorem omega_bounds {A d : ℝ} (ha : 0 < A) (hd : d ∈ Icc (0 : ℝ) 1) :
    omega A d ∈ Icc (0 : ℝ) 1 := by
  have hn := mul_nonneg ha.le (alpha_mem_Icc hd).1
  have hp : 0 < (1-d)^2 + A*α d := by
    by_cases h : d = 1
    · simp [h, alpha_one, ha]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h))) hn
  exact ⟨div_nonneg (sq_nonneg _) hp.le, (div_le_one hp).mpr (le_add_of_nonneg_right hn)⟩

theorem compliance {A d : ℝ} (ha : 0 < A) (hd : d ∈ Ico (0 : ℝ) 1) :
    1 / omega A d - 1 = phi A d := by
  have hy := sub_pos.mpr hd.2
  have hp := add_pos_of_pos_of_nonneg (sq_pos_of_pos hy)
    (mul_nonneg ha.le (alpha_mem_Icc (show d ∈ Icc (0 : ℝ) 1 from ⟨hd.1,hd.2.le⟩)).1)
  unfold omega phi
  field_simp
  ring

theorem omega_endpoints {A : ℝ} (_ha : 0 < A) : omega A 0 = 1 ∧ omega A 1 = 0 := by
  simp [omega, alpha_zero]

theorem phi_hasDerivAt (A : ℝ) {d : ℝ} (hd : d < 1) :
    HasDerivAt (phi A) (2*A/(1-d)^3) d := by
  have hn := (sub_pos.mpr hd).ne'
  have D := ((alpha_hasDerivAt d).const_mul A).fun_div
    (((hasDerivAt_id' d).const_sub 1).pow 2) (pow_ne_zero 2 hn)
  apply D.congr_deriv
  norm_num [α]
  field_simp
  ring

/-- ODE in t = x/b from the active equality W17 (B.1a); q is d_tt. -/
theorem active_iff (M : Material) {A b d : ℝ} (hb : 0 < b) (hd : d < 1)
    (σ q : ℝ) :
    (σ^2/(2*M.E)*deriv (phi A) d =
      M.G/(π*b)*(deriv α d - 2*q)) ↔
    q = (1-d) - (π * (b*A) * σ^2 / (2*M.E*M.G))/(1-d)^3 := by
  have he := M.Epos
  have hg := M.Gpos
  have hy := sub_pos.mpr hd
  rw [(phi_hasDerivAt A hd).deriv, (alpha_hasDerivAt d).deriv]
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem calibrated_pos (M : Material) {f b : ℝ} (hf : 0 < f) (hb : 0 < b) :
    0 < calibrated M f b := by
  have := M.Epos
  have := M.Gpos
  unfold calibrated lch
  positivity

theorem strength_pos (M : Material) {b A : ℝ} (hb : 0 < b) (ha : 0 < A) :
    0 < strength M b A := by
  have := M.Epos
  have := M.Gpos
  unfold strength
  positivity

theorem strength_sq (M : Material) {b A : ℝ} (hb : 0 < b) (ha : 0 < A) :
    strength M b A ^ 2 = 2*M.E*M.G/(π*(b*A)) := by
  have := M.Epos
  have := M.Gpos
  exact Real.sq_sqrt (by positivity)

/-- Pairwise form of the scale criterion. No regularity in b is required. -/
theorem strength_iff (M : Material) {b c A B : ℝ} (hb : 0 < b) (hc : 0 < c)
    (ha : 0 < A) (hB : 0 < B) :
    strength M b A = strength M c B ↔ b*A = c*B := by
  constructor
  · intro h
    have he := M.Epos
    have hg := M.Gpos
    have e := congrArg (fun x : ℝ => x^2) h
    change strength M b A ^ 2 = strength M c B ^ 2 at e
    rw [strength_sq M hb ha, strength_sq M hc hB] at e
    field_simp at e
    linarith only [e]
  · intro h
    unfold strength
    rw [h]

theorem strength_calibrated (M : Material) {f b : ℝ} (hf : 0 < f) (hb : 0 < b) :
    strength M b (calibrated M f b) = f := by
  have he := M.Epos
  have hg := M.Gpos
  unfold strength calibrated lch
  rw [show 2*M.E*M.G / (π*(b*(2*(M.E*M.G/f^2)/(π*b)))) = f^2 by field_simp]
  exact Real.sqrt_sq hf.le

/-- Mechanical equilibrium σ' = 0 on a connected bar with no body force. -/
theorem uniform_stress {σ : ℝ → ℝ} {l r : ℝ} (hlr : l < r)
    (hc : ContinuousOn σ (Icc l r)) (he : ∀ x ∈ Ioo l r, HasDerivAt σ 0 x) :
    σ r = σ l := by
  obtain ⟨_,_,h⟩ := exists_hasDerivAt_eq_slope σ (fun _ => 0) hlr hc he
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.mpr hlr.ne'))

end LeanPF.Wu
