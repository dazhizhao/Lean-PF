module

public import LeanPF.Gamma.Mesh
public import LeanPF.Gamma.CellLimit

/-! # A single physical jump distinguishes the scaling limits -/

@[expose] public section
namespace LeanPF.Gamma
open Real Set Filter MeasureTheory
open scoped ENNReal Topology

variable {L E G A B r : ℝ}

noncomputable def jumpProfile (L r t : ℝ) := if t < L / 2 then 0 else r

theorem jump_meas (L r : ℝ) : Integrable (jumpProfile L r) (rod L) := by
  have he : jumpProfile L r = (Ici (L / 2)).indicator (fun _ => r) := by
    ext t
    simp [jumpProfile, indicator, ← not_lt]
  rw [he]
  exact (integrable_const _).indicator measurableSet_Ici

noncomputable def jumpState (L r : ℝ) : State L :=
  ((jump_meas L r).toL1 _, Integrable.toL1 (fun _ => 1) (integrable_const _))

theorem jump_displacement (L r : ℝ) :
    ∀ᵐ t ∂rod L, (jumpState L r).1 t = jumpProfile L r t :=
  (jump_meas L r).coeFn_toL1

theorem jump_intact (L r : ℝ) : ∀ᵐ t ∂rod L, (jumpState L r).2 t = 1 :=
  (integrable_const (μ := rod L) (1 : ℝ)).coeFn_toL1

private theorem jump_bill {S : Set ℝ} (P : Grid L S) (hE : 0 < E) (hG : 0 < G)
    (hA : 0 < A) (hr : 0 ≤ r) {u : ℝ → ℝ}
    (hu : ∀ t ∈ S, u t = jumpProfile L r t) :
    P.bill E G A u ≤ G * surface (strength E G A * r / (2 * G)) := by
  let s := strength E G A * r / (2 * G)
  let M := G * surface s
  let p := fun i => jumpProfile L M (P.x i)
  have hs : 0 ≤ s := by unfold s strength; positivity
  have hm := mul_nonneg hG.le (surface_nonneg hs)
  have step (i : ℕ) (hi : i < P.n) :
      fee E G A (P.x i) (P.x (i+1)) (u (P.x i)) (u (P.x (i+1))) ≤ p (i+1) - p i := by
    have hd := P.step i hi
    have dl : 0 < (P.x (i+1) - P.x i) / (π * A) := div_pos (sub_pos.mpr hd) (by positivity)
    rw [hu _ (P.good i hi.le), hu _ (P.good _ hi)]
    unfold p fee jumpProfile
    rcases lt_or_ge (P.x i) (L / 2) with hl | hl
    · rw [ite_eq_left hl, ite_eq_left hl]
      rcases lt_or_ge (P.x (i+1)) (L / 2) with h | h
      · simp [h, cost_zero dl]
      simp only [ite_eq_right (not_lt.mpr h), sub_zero, abs_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (cost_surface_error dl hs).1) hG.le
    · simp [not_lt.mpr hl, not_lt.mpr (hl.trans hd.le), cost_zero dl]
  refine le_trans (Finset.sum_le_sum (s := Finset.range P.n)
    (fun i hi => step i (Finset.mem_range.mp hi))) ?_
  rw [Finset.sum_range_sub]
  change p _ - p _ ≤ M
  unfold p jumpProfile
  change 0 ≤ M at hm
  split_ifs <;> linarith

private theorem jump_bound {S : Set ℝ} {u : ℝ → ℝ} (hL : 0 < L) (hE : 0 < E)
    (hG : 0 < G) (hA : 0 < A) (hr : 0 ≤ r) (hs : ∀ᵐ t ∂rod L, t ∈ S)
    (hu : ∀ᵐ t ∂rod L, u t = jumpProfile L r t) :
    ENNReal.ofReal (G * surface (strength E G A * r / (2 * G))) ≤
      variationCost L E G A u S := by
  by_cases hf : variationCost L E G A u S = ∞
  · exact hf.symm ▸ le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hf]
  let V := (variationCost L E G A u S).toReal
  let s := strength E G A * r / (2 * G)
  have hsp : 0 ≤ s := by unfold s strength; positivity
  by_contra! h
  change V < G * surface s at h
  let δ := (G * surface s - V) * (π * A) / (2 * G)
  have hp : 0 < δ := div_pos (mul_pos (sub_pos.mpr h) (by positivity)) (by positivity)
  let H := {t | t ∈ S ∧ u t = jumpProfile L r t}
  have hh : ∀ᵐ t ∂rod L, t ∈ H := hs.and hu
  obtain ⟨a,ha,ha'⟩ := good_interior hh (le_max_left 0 (L/2 - δ))
    (show max 0 (L/2 - δ) < L/2 by rw [max_lt_iff]; constructor <;> linarith) (by linarith)
  obtain ⟨d,hd,hd'⟩ := good_interior hh (show 0 ≤ L/2 by linarith)
    (show L/2 < min L (L/2 + δ) by rw [lt_min_iff]; constructor <;> linarith) (min_le_left _ _)
  have had := ha.2.trans hd.1
  have ha0 := (le_max_left _ _).trans_lt ha.1
  have hdL := hd.2.trans_le (min_le_left _ _)
  let P : Grid L S := {
    n := 1
    x := fun i => if i = 0 then a else d
    inside := fun _ _ => by
      split
      · exact ⟨ha0, had.trans hdL⟩
      exact ⟨ha0.trans had, hdL⟩
    good := fun _ _ => by
      split
      · exact ha'.1
      exact hd'.1
    step := fun i hi => by simp [show i = 0 by omega, had] }
  have hfee : P.bill E G A u ≤ V := (ENNReal.ofReal_le_iff_le_toReal hf).mp
    (le_iSup (fun p : Grid L S => ENNReal.ofReal (p.bill E G A u)) P)
  have hlu := ha'.2
  have hru := hd'.2
  simp only [jumpProfile, ite_eq_left ha.2] at hlu
  simp only [jumpProfile, ite_eq_right hd.1.not_gt] at hru
  simp only [P, Grid.bill, Finset.sum_range_one, ite_true, Nat.zero_add, one_ne_zero,
    ite_false, hlu, hru, fee, sub_zero, abs_of_nonneg hr] at hfee
  have hdif : d - a < 2 * δ := by
    linarith [(le_max_right _ _).trans_lt ha.1, hd.2.trans_le (min_le_right _ _)]
  have hgap : G * ((d-a)/(π*A)) < G * surface s - V := by
    unfold δ at hdif
    field_simp at hdif ⊢
    linarith
  have hδ := (cost_surface_error (div_pos (sub_pos.mpr had)
    (by positivity : 0 < π * A)) hsp).2
  change G * cost ((d-a)/(π*A)) s ≤ V at hfee
  linarith [mul_le_mul_of_nonneg_left hδ hG.le]

/-- The value holds on the L¹ quotient. The two sampling nodes may move
towards the notch through any conull set. -/
theorem target_jump (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) (hr : 0 ≤ r) :
    target E G A (jumpState L r) =
      ENNReal.ofReal (G * surface (strength E G A * r / (2 * G))) := by
  rw [target, ite_eq_left (jump_intact L r), partition]
  apply le_antisymm
  · let S := {t | (jumpState L r).1 t = jumpProfile L r t}
    refine iInf_le_of_le (⟨S,jump_displacement L r⟩ : {s : Set ℝ // ∀ᵐ t ∂rod L, t ∈ s}) ?_
    apply iSup_le
    intro P
    exact ENNReal.ofReal_le_ofReal (jump_bill P hE hG hA hr (fun _ ht => ht))
  apply le_iInf
  intro S
  exact jump_bound hL hE hG hA hr S.2 (jump_displacement L r)



private theorem jump_surface_pos {s : ℝ} (h : 0 < s) : 0 < surface s := by
  rcases le_total 1 s with h' | h'
  · rw [surface_saturated h']
    exact one_pos
  rw [surface_quadratic h']
  nlinarith

theorem jump_positive (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hA : 0 < A) (hr : 0 < r) : 0 < target E G A (jumpState L r) := by
  rw [target_jump hL hE hG hA hr.le]
  exact ENNReal.ofReal_pos.mpr (mul_pos hG (jump_surface_pos (by unfold strength; positivity)))

theorem jump_strict (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hA : 0 < A) (hAB : A < B) (hr : 0 < r) (hs : strength E G B * r < 2 * G) :
    target E G B (jumpState L r) < target E G A (jumpState L r) := by
  have hB := hA.trans hAB
  have h : strength E G B < strength E G A := by
    apply sqrt_lt_sqrt (by positivity)
    exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (mul_lt_mul_of_pos_left hAB pi_pos)
  let s := strength E G B * r / (2 * G)
  let t := strength E G A * r / (2 * G)
  have hst : s < t :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h hr) (by positivity)
  have ht : 0 < t := by unfold t strength; positivity
  have h₁ : s < 1 := (div_lt_one (by positivity)).mpr hs
  rw [target_jump hL hE hG hA hr.le, target_jump hL hE hG hB hr.le]
  apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos hG (jump_surface_pos ht))).mpr
  apply mul_lt_mul_of_pos_left _ hG
  change surface s < surface t
  rw [surface_quadratic h₁.le]
  rcases le_total 1 t with h' | h'
  · rw [surface_saturated h']
    exact sub_lt_self _ (sq_pos_of_pos (sub_pos.mpr h₁))
  rw [surface_quadratic h']
  nlinarith

theorem distinguish_scales (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hA : 0 < A) (hAB : A < B) :
    ∃ r : ℝ, 0 < r ∧ target E G B (jumpState L r) < target E G A (jumpState L r) := by
  have hB := hA.trans hAB
  have hf : 0 < strength E G B := by unfold strength; positivity
  refine ⟨G / strength E G B, div_pos hG hf, jump_strict hL hE hG hA hAB (by positivity) ?_⟩
  rw [mul_div_cancel₀ _ hf.ne']
  linarith

/-- With no upper bound on the effective strength, every nonzero jump can
attain the Griffith plateau. -/
theorem jump_supremum (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hr : 0 < r) :
    (⨆ a : {a : ℝ // 0 < a}, target E G a.val (jumpState L r)) = ENNReal.ofReal G := by
  apply le_antisymm
  · apply iSup_le
    intro a
    rw [target_jump hL hE hG a.2 hr.le]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_right hG.le (surface_le_one _)
  let A := E * r ^ 2 / (2 * π * G)
  have hA : 0 < A := by unfold A; positivity
  have he : strength E G A = 2 * G / r := by
    unfold strength A
    rw [show 2 * E * G / (π * (E * r ^ 2 / (2 * π * G))) = (2 * G / r)^2 by field_simp]
    exact sqrt_sq (by positivity)
  refine le_iSup_of_le (⟨A,hA⟩ : {a : ℝ // 0 < a}) ?_
  rw [target_jump hL hE hG hA hr.le, he, div_mul_cancel₀ _ hr.ne',
    div_self (by positivity : 2 * G ≠ 0), surface_saturated le_rfl, mul_one]

theorem distinguish_brittle (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) :
    ∃ r : ℝ, 0 < r ∧ target E G A (jumpState L r) <
      ⨆ a : {a : ℝ // 0 < a}, target E G a.val (jumpState L r) := by
  obtain ⟨r, hr, h⟩ := distinguish_scales hL hE hG (half_pos hA) (half_lt_self hA)
  exact ⟨r, hr, h.trans_le (le_iSup (fun a : {a : ℝ // 0 < a} =>
    target E G a.val (jumpState L r)) ⟨A / 2, half_pos hA⟩)⟩

theorem jump_at_infty (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hr : 0 ≤ r) :
    Tendsto (fun a : ℝ => target E G a (jumpState L r)) atTop (𝓝 0) := by
  have hu : Tendsto (strength E G) atTop (𝓝 0) := by
    have hi := (tendsto_const_nhds (x := 2 * E * G)).div_atTop
      (tendsto_id.const_mul_atTop pi_pos)
    have h := hi.sqrt
    rw [sqrt_zero] at h
    exact h
  have hs := (hu.mul_const r).div_const (2 * G)
  simp only [zero_mul, zero_div] at hs
  have h := (((hs.const_sub 1).pow 2).const_sub 1).const_mul G
  simp only [sub_zero, one_pow, sub_self, mul_zero] at h
  have h' := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), hs.eventually (gt_mem_nhds zero_lt_one)]
    with a ha hsmall
  rw [target_jump hL hE hG ha hr, surface_quadratic hsmall.le]



theorem jump_infimum (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hr : 0 ≤ r) :
    (⨅ a : {a : ℝ // 0 < a}, target E G a.val (jumpState L r)) = 0 := by
  apply le_antisymm _ bot_le
  refine ge_of_tendsto (jump_at_infty hL hE hG hr) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact iInf_le (fun a : {a : ℝ // 0 < a} => target E G a.val (jumpState L r)) ⟨a,ha⟩

end LeanPF.Gamma
