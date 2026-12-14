module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Normalized interval energy for the associated linear cohesive law

The admissible parameters are length l > 0 and displacement magnitude s ≥ 0.
The compliance formulation can have an infimum at infinity, while the
equivalent formulation in terms of the crack opening always has a minimizer.
-/

@[expose] public section
namespace LeanPF.Gamma

open Set Filter
open scoped Topology

/-- Normalized cohesive energy of a jump with nonnegative magnitude. -/
noncomputable def surface (s : ℝ) : ℝ := 1 - (max (1 - s) 0) ^ 2

/-- Cell cost, with length in units of twice the characteristic length. -/
noncomputable def cost (l s : ℝ) : ℝ :=
  if l < 1 then
    if s ≤ l then s ^ 2 / l else if s < 1 then 1 - (1 - s) ^ 2 / (1 - l) else 1
  else min (s ^ 2 / l) 1

/-- At a tie in a long rod the selected minimizer is the elastic one. -/
noncomputable def opening (l s : ℝ) : ℝ :=
  if l < 1 then
    if s ≤ l then 0 else if s < 1 then (s - l) / (1 - l) else s
  else if s ^ 2 / l ≤ 1 then 0 else s

theorem surface_quadratic {s : ℝ} (hs : s ≤ 1) : surface s = 1 - (1 - s) ^ 2 := by
  rw [surface, max_eq_left (sub_nonneg.mpr hs)]

theorem surface_saturated {s : ℝ} (hs : 1 ≤ s) : surface s = 1 := by
  simp [surface, max_eq_right (sub_nonpos.mpr hs)]

theorem surface_zero : surface 0 = 0 := by norm_num [surface]

theorem surface_mono : Monotone surface := by
  intro s t h
  exact sub_le_sub_left (pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub_left h 1) le_rfl) 2) 1

theorem surface_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ surface s :=
  surface_zero.symm.le.trans (surface_mono hs)

theorem surface_le_one (s : ℝ) : surface s ≤ 1 := sub_le_self _ (sq_nonneg _)

private theorem elastic_le {l s X : ℝ} (hl : 0 < l) (hx : 0 ≤ X)
    (h : s ^ 2 * (1 + X) ≤ l * (l + X)) :
    s ^ 2 / l ≤ X / (1 + X) + s ^ 2 / (l + X) := by
  have h1 : 0 < 1 + X := by linarith
  have h2 : 0 < l + X := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hx]

private theorem saturated_le {l s X : ℝ} (hl : 0 < l) (hx : 0 ≤ X)
    (h : l + X ≤ s ^ 2 * (1 + X)) :
    1 ≤ X / (1 + X) + s ^ 2 / (l + X) := by
  have h1 : 0 < 1 + X := by linarith
  have h2 : 0 < l + X := by linarith
  field_simp
  linarith only [h]

theorem compliance_gap {l s X : ℝ} (hl : 0 < l) (hl1 : l < 1) (hx : 0 ≤ X) :
    X / (1 + X) + s ^ 2 / (l + X) - (1 - (1 - s) ^ 2 / (1 - l)) =
      ((1 - s) * X - (s - l)) ^ 2 / ((1 - l) * (1 + X) * (l + X)) := by
  have h1 : 0 < 1 + X := by linarith
  have h2 : 0 < l + X := by linarith
  have h3 := sub_pos.mpr hl1
  field_simp
  ring

/-- Uniform lower estimate, valid for all rod lengths and displacement magnitudes. -/
theorem cost_le_compliance {l s X : ℝ} (hl : 0 < l) (hs : 0 ≤ s) (hx : 0 ≤ X) :
    cost l s ≤ X / (1 + X) + s ^ 2 / (l + X) := by
  have h1 : 0 < 1 + X := by linarith
  have h2 : 0 < l + X := by linarith
  unfold cost
  split
  next hl1 =>
    split
    next h =>
      apply elastic_le hl hx
      have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs h 2) h1.le
      linarith only [h', mul_nonneg (mul_nonneg hl.le (sub_nonneg.mpr hl1.le)) hx]
    split
    next _ =>
      refine sub_nonneg.mp ?_
      rw [compliance_gap hl hl1 hx]
      exact div_nonneg (sq_nonneg _) (mul_pos (mul_pos (sub_pos.mpr hl1) h1) h2).le
    next h =>
      apply saturated_le hl hx
      nlinarith only [hl1, mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ zero_le_one (le_of_not_gt h) 2) h1.le]
  next hl1 =>
    rcases le_total (s ^ 2) l with h|h
    · refine (min_le_left _ _).trans (elastic_le hl hx ?_)
      nlinarith only [mul_le_mul_of_nonneg_right h h1.le,
        mul_le_mul_of_nonneg_left (le_of_not_gt hl1) hl.le]
    · refine (min_le_right _ _).trans (saturated_le hl hx ?_)
      nlinarith only [mul_le_mul_of_nonneg_right h h1.le,
        mul_le_mul_of_nonneg_right (le_of_not_gt hl1) hx]

theorem compliance_tendsto_one (l s : ℝ) :
    Tendsto (fun X : ℝ => X / (1 + X) + s ^ 2 / (l + X)) atTop (𝓝 1) := by
  have h (c : ℝ) : Tendsto (fun X : ℝ => c + X) atTop atTop := by
    apply tendsto_atTop.2
    intro t
    filter_upwards [eventually_ge_atTop (t - c)] with X hX
    linarith
  have hf := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (h 1))).add
      ((tendsto_const_nhds (x := s ^ 2)).div_atTop (h l))
  rw [sub_zero, add_zero] at hf
  apply hf.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  have h1 : 0 < 1 + X := by linarith
  congr 1
  field_simp
  ring

theorem cost_compliance_isGLB {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) :
    IsGLB ((fun X => X / (1 + X) + s ^ 2 / (l + X)) '' Ici (0 : ℝ)) (cost l s) := by
  constructor
  · rintro _ ⟨X,hX,rfl⟩
    exact cost_le_compliance hl hs hX
  intro r hr
  have h (X : ℝ) (hx : 0 ≤ X) : r ≤ X / (1 + X) + s ^ 2 / (l + X) :=
    hr ⟨X,hx,rfl⟩
  have hz : r ≤ s ^ 2 / l := by simpa using h 0 le_rfl
  have ho : r ≤ 1 := ge_of_tendsto (compliance_tendsto_one l s)
    (eventually_atTop.2 ⟨0,h⟩)
  unfold cost
  split
  next hl1 =>
    split
    · exact hz
    next hsl =>
      split
      next hs1 =>
        have hx := div_nonneg (sub_nonneg.mpr (le_of_not_ge hsl)) (sub_nonneg.mpr hs1.le)
        have he := compliance_gap (s := s) hl hl1 hx
        rw [mul_div_cancel₀ _ (sub_pos.mpr hs1).ne', sub_self, zero_pow (by decide : 2 ≠ 0),
          zero_div] at he
        exact (h _ hx).trans (sub_eq_zero.mp he).le
      · exact ho
  · exact le_min hz ho

theorem cost_le_one {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) : cost l s ≤ 1 :=
  ge_of_tendsto (compliance_tendsto_one l s)
    (eventually_atTop.2 ⟨0,fun _ hx => cost_le_compliance hl hs hx⟩)

theorem cost_le_elastic {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) : cost l s ≤ s ^ 2 / l := by
  simpa using cost_le_compliance hl hs (le_refl 0)

theorem cost_nonneg {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) : 0 ≤ cost l s := by
  apply (cost_compliance_isGLB hl hs).2
  rintro _ ⟨X,(hx : 0 ≤ X),rfl⟩
  dsimp
  positivity

theorem cost_zero {l : ℝ} (hl : 0 < l) : cost l 0 = 0 :=
  le_antisymm (by simpa using cost_le_elastic hl (le_refl 0)) (cost_nonneg hl le_rfl)

/-- This estimate also permits overshoot, which simplifies comparisons between loads. -/
theorem cost_le_split {l s w : ℝ} (hl : 0 < l) (hs : 0 ≤ s) (hw : 0 ≤ w) :
    cost l s ≤ (s - w) ^ 2 / l + surface w := by
  rcases lt_or_ge w 1 with hw1|hw1
  · have hp := sub_pos.mpr hw1
    have hx := div_nonneg hw hp.le
    refine (cost_le_compliance hl hs hx).trans ?_
    rw [surface_quadratic hw1.le]
    have h3 : 0 < l * (1 - w) + w := add_pos_of_pos_of_nonneg (mul_pos hl hp) hw
    rw [show 1 + w / (1 - w) = 1 / (1 - w) by field_simp; ring,
        show l + w / (1 - w) = (l * (1 - w) + w) / (1 - w) by field_simp]
    field_simp
    linarith only [mul_nonneg hw (sq_nonneg (s - w - l * (1 - w)))]
  · rw [surface_saturated hw1]
    exact (cost_le_one hl hs).trans (le_add_of_nonneg_left (div_nonneg (sq_nonneg _) hl.le))

theorem cost_le_opening {l s w : ℝ} (hl : 0 < l) (hs : 0 ≤ s) (hw : w ∈ Icc (0 : ℝ) s) :
    cost l s ≤ (s - w) ^ 2 / l + surface w := cost_le_split hl hs hw.1

theorem opening_optimal {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) :
    opening l s ∈ Icc (0 : ℝ) s ∧ (s - opening l s) ^ 2 / l + surface (opening l s) = cost l s := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) s := left_mem_Icc.mpr hs
  have ho : s ∈ Icc (0 : ℝ) s := right_mem_Icc.mpr hs
  unfold opening cost
  split
  next hl1 =>
    split
    · simp [hz, surface_zero]
    next hsl =>
      split
      next hs1 =>
        have h := sub_pos.mpr hl1
        have hw : (s - l) / (1 - l) ≤ s := (div_le_iff₀ h).mpr (by nlinarith)
        refine ⟨⟨div_nonneg (sub_nonneg.mpr (le_of_not_ge hsl)) h.le, hw⟩, ?_⟩
        rw [surface_quadratic (hw.trans hs1.le)]
        field_simp
        ring
      next hs1 => simp [ho, surface_saturated (le_of_not_gt hs1)]
  next hl1 =>
    split
    next h => simp [hz,surface_zero,min_eq_left h]
    next h =>
      have h' : l < s ^ 2 := by simpa using (lt_div_iff₀ hl).mp (lt_of_not_ge h)
      have hs1 : 1 ≤ s := by nlinarith
      simp [ho,surface_saturated hs1,min_eq_right (le_of_not_ge h)]

theorem cost_opening_isLeast {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) :
    IsLeast ((fun w => (s - w) ^ 2 / l + surface w) '' Icc (0 : ℝ) s) (cost l s) := by
  refine ⟨⟨opening l s,opening_optimal hl hs⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact cost_le_opening hl hs hw

theorem cost_opening_isGLB {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) :
    IsGLB ((fun w => (s - w) ^ 2 / l + surface w) '' Icc (0 : ℝ) s) (cost l s) :=
  (cost_opening_isLeast hl hs).isGLB

theorem surface_increment {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    surface t ≤ surface s + 2 * (t - s) := by
  rcases le_total 1 s with h1|h1
  · rw [surface_saturated h1, surface_saturated (h1.trans h)]
    linarith
  rw [surface_quadratic h1]
  rcases le_total 1 t with h2|h2
  · rw [surface_saturated h2]
    nlinarith
  rw [surface_quadratic h2]
  nlinarith

theorem cost_mono {l s t : ℝ} (hl : 0 < l) (hs : 0 ≤ s) (h : s ≤ t) :
    cost l s ≤ cost l t := by
  apply (cost_compliance_isGLB hl (hs.trans h)).2
  rintro _ ⟨X,(hx : 0 ≤ X),rfl⟩
  exact (cost_le_compliance hl hs hx).trans (add_le_add_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs h 2) (add_nonneg hl.le hx)) _)

theorem cost_antitone {l m s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) (h : l ≤ m) :
    cost m s ≤ cost l s := by
  apply (cost_compliance_isGLB hl hs).2
  rintro _ ⟨X,(hx : 0 ≤ X),rfl⟩
  exact (cost_le_compliance (hl.trans_le h) hs hx).trans (add_le_add_right
    (div_le_div_of_nonneg_left (sq_nonneg _) (add_pos_of_pos_of_nonneg hl hx)
      (add_le_add_left h _)) _)

theorem cost_increment {l s t : ℝ} (hl : 0 < l) (hs : 0 ≤ s) (h : s ≤ t) :
    cost l t ≤ cost l s + 2 * (t - s) := by
  obtain ⟨hw,he⟩ := opening_optimal hl hs
  have hp : opening l s ≤ opening l s + (t - s) := le_add_of_nonneg_right (sub_nonneg.mpr h)
  refine (cost_le_split hl (hs.trans h) (hw.1.trans hp)).trans ?_
  rw [show t - (opening l s + (t - s)) = s - opening l s by ring]
  linarith only [he,surface_increment hw.1 hp]

theorem cost_reduction {l m s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) (h : l ≤ m) :
    cost l s ≤ cost m s + (m - l) := by
  have hm := hl.trans_le h
  obtain ⟨hw,he⟩ := opening_optimal hm hs
  let q := (s - opening m s) / m
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hw.2) hm.le
  have hqw : m * q = s - opening m s := mul_div_cancel₀ _ hm.ne'
  have hp : opening m s ≤ opening m s + (m - l) * q :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) hq)
  refine (cost_le_split hl hs (hw.1.trans hp)).trans ?_
  rw [show s - (opening m s + (m - l) * q) = l * q by linarith only [hqw],
    show (l * q) ^ 2 / l = l * q ^ 2 by field_simp]
  rw [← hqw, show (m * q) ^ 2 / m = m * q ^ 2 by field_simp] at he
  linarith only [he,surface_increment hw.1 hp,mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (1 - q))]

private theorem cost_perturbation {l m s t : ℝ} (hl : 0 < l) (hm : 0 < m)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cost l s ≤ cost m t + |l - m| + 2 * |s - t| := by
  have h : cost l t ≤ cost m t + |l - m| := by
    rcases le_total l m with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      exact cost_reduction hl ht h
    · exact (cost_antitone hm ht h).trans (le_add_of_nonneg_right (abs_nonneg _))
  rcases le_total s t with h'|h'
  · exact ((cost_mono hl hs h').trans h).trans (le_add_of_nonneg_right (by positivity))
  rw [abs_of_nonneg (sub_nonneg.mpr h')]
  exact (cost_increment hl ht h').trans (add_le_add_left h _)

theorem cost_lipschitz {l m s t : ℝ} (hl : 0 < l) (hm : 0 < m) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |cost l s - cost m t| ≤ |l - m| + 2 * |s - t| := by
  have h := cost_perturbation hm hl ht hs
  rw [abs_sub_comm m l,abs_sub_comm t s] at h
  exact abs_le.mpr ⟨by linarith only [h],by linarith only [cost_perturbation hl hm hs ht]⟩

theorem cost_tendsto {ι : Type*} {F : Filter ι} {l s : ℝ} {L S : ι → ℝ}
    (hl : 0 < l) (hs : 0 ≤ s) (hL : Tendsto L F (𝓝 l)) (hS : Tendsto S F (𝓝 s))
    (hn : ∀ᶠ i in F, 0 ≤ S i) : Tendsto (fun i => cost (L i) (S i)) F (𝓝 (cost l s)) := by
  have h := (hL.sub_const l).abs.add ((hS.sub_const s).abs.const_mul 2)
  simp only [sub_self, abs_zero, mul_zero, add_zero] at h
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ h
  filter_upwards [hn, hL.eventually (lt_mem_nhds hl)] with i hSi hLi
  rw [Real.dist_eq]
  exact cost_lipschitz hLi hl hSi hs

end LeanPF.Gamma
