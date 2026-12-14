module

public import LeanPF.Gamma.Partition
public import Mathlib.Topology.Order.Monotone

/-! A cumulative budget controls the truncated oscillation on any finite-cost
conull set. This gives boundedness and continuity there except at countably many points. -/

@[expose] public section
namespace LeanPF.Gamma
open Real MeasureTheory Set Filter
open scoped Topology ENNReal

variable {L E G A : ℝ} {S : Set ℝ} {u : ℝ → ℝ}

theorem truncate_le {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) : min 1 s ≤ cost l s + l := by
  by_cases h : s ≤ l
  · exact (min_le_right _ _).trans (le_add_of_nonneg_of_le (cost_nonneg hl hs) h)
  by_cases h1 : 1 ≤ l
  · exact (min_le_left _ _).trans (le_add_of_nonneg_of_le (cost_nonneg hl hs) h1)
  unfold cost
  rw [ite_eq_left (not_le.mp h1), ite_eq_right h]
  split
  next ht =>
    rw [min_eq_right ht.le]
    have h' : (1-s)^2/(1-l) ≤ 1-s := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  next => linarith [min_le_left (1:ℝ) s]

def Grid.extend (P : Grid L S) {y : ℝ} (hy : y ∈ S ∩ Ioo 0 L) (h : P.x P.n < y) :
    Grid L S where
  n := P.n+1
  x j := if j ≤ P.n then P.x j else y
  inside j hj := by
    split
    · exact P.inside _ (by omega)
    · exact hy.2
  good j hj := by
    split
    · exact P.good _ (by omega)
    · exact hy.1
  step j hj := by
    rw [ite_eq_left (show j ≤ P.n by omega)]
    split
    · exact P.step _ (by omega)
    · rwa [show j = P.n by omega]

theorem Grid.extend_bill (P : Grid L S) {y : ℝ} (hy : y ∈ S ∩ Ioo 0 L)
    (h : P.x P.n < y) (E G A : ℝ) (u : ℝ → ℝ) :
    (P.extend hy h).bill E G A u =
    P.bill E G A u + fee E G A (P.x P.n) y (u (P.x P.n)) (u y) := by
  simp only [Grid.bill,Grid.extend,Finset.sum_range_succ,ite_true,le_refl,
    Nat.not_succ_le_self,ite_false]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h' := Finset.mem_range.mp hj
  rw [ite_eq_left h'.le, ite_eq_left (show j+1 ≤ P.n by omega)]

noncomputable def history (L E G A : ℝ) (u : ℝ → ℝ) (S : Set ℝ) (x : ℝ) :=
  {r | ∃ P : Grid L S, P.x P.n = x ∧ P.bill E G A u = r}

noncomputable def control (L E G A : ℝ) (u : ℝ → ℝ) (S : Set ℝ) (x : ℝ) :=
  sSup (history L E G A u S x) / G + x/(π*A)

theorem history_zero {x : ℝ} (hx : x ∈ S ∩ Ioo 0 L) :
    0 ∈ history L E G A u S x := by
  let P : Grid L S := ⟨0,fun _ => x,fun _ _ => hx.2, fun _ _ => hx.1, fun _ h => by omega⟩
  exact ⟨P,rfl,by simp [Grid.bill,P]⟩

theorem history_bound (hf : variationCost L E G A u S ≠ ∞) (x : ℝ) :
    ∀ r ∈ history L E G A u S x, r ≤ (variationCost L E G A u S).toReal := by
  rintro _ ⟨P,_,rfl⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hf).mp (le_iSup
    (fun P : Grid L S => ENNReal.ofReal (P.bill E G A u)) P)

theorem control_increment (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hf : variationCost L E G A u S ≠ ∞) {x y : ℝ} (hx : x ∈ S ∩ Ioo 0 L)
    (hy : y ∈ S ∩ Ioo 0 L) (h : x < y) :
    min 1 (strength E G A * |u y - u x| / (2*G)) ≤
      control L E G A u S y - control L E G A u S x := by
  have kd : sSup (history L E G A u S x) ≤ sSup (history L E G A u S y) -
      fee E G A x y (u x) (u y) := by
    apply csSup_le ⟨0,history_zero hx⟩
    rintro _ ⟨P,hx',rfl⟩
    subst x
    apply le_sub_iff_add_le.mpr
    rw [← Grid.extend_bill P hy h]
    apply le_csSup (s := history L E G A u S y) ⟨_,history_bound hf y⟩
    exact ⟨P.extend hy h,by simp [Grid.extend],rfl⟩
  have hs : 0 < strength E G A := by unfold strength; positivity
  have hm := truncate_le (div_pos (sub_pos.mpr h) (by positivity : 0 < π*A))
    (by positivity : 0 ≤ strength E G A * |u y - u x| / (2*G))
  unfold control
  apply hm.trans
  unfold fee at kd
  have ht := div_le_div_of_nonneg_right kd hG.le
  rw [sub_div,mul_div_cancel_left₀ _ hG.ne'] at ht
  rw [sub_div] at ht ⊢
  linarith

theorem control_abs (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hf : variationCost L E G A u S ≠ ∞) {x y : ℝ} (hx : x ∈ S ∩ Ioo 0 L)
    (hy : y ∈ S ∩ Ioo 0 L) :
    min 1 (strength E G A * |u y - u x| / (2*G)) ≤
      |control L E G A u S y - control L E G A u S x| := by
  rcases lt_trichotomy x y with h|h|h
  · exact (control_increment hE hG hA hf hx hy h).trans (le_abs_self _)
  · subst y; simp
  · rw [abs_sub_comm,abs_sub_comm (control _ _ _ _ _ _ y)]
    exact (control_increment hE hG hA hf hy hx h).trans (le_abs_self _)

theorem regular_points (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hf : variationCost L E G A u S ≠ ∞) :
    Set.Countable {x ∈ S ∩ Ioo 0 L | ¬ContinuousWithinAt u (S ∩ Ioo 0 L) x} := by
  let f := control L E G A u S
  have hp : 0 < strength E G A := by unfold strength; positivity
  have hm : MonotoneOn f (S ∩ Ioo 0 L) := by
    intro x hx y hy h
    rcases h.eq_or_lt with he|he
    · exact by subst y; exact le_rfl
    exact sub_nonneg.mp ((le_min zero_le_one (by positivity)).trans
      (control_increment hE hG hA hf hx hy he))
  apply hm.countable_not_continuousWithinAt.mono
  rintro x ⟨hx,hx'⟩
  refine ⟨hx,fun hc => hx' ?_⟩
  rw [Metric.continuousWithinAt_iff] at hc ⊢
  intro ε hε
  obtain ⟨δ,hd,hd'⟩ := hc (min 1 (strength E G A * ε/(2*G))) (by positivity)
  refine ⟨δ,hd,?_⟩
  intro y hy h
  have ht := hd' hy h
  rw [Real.dist_eq] at ht ⊢
  have hb := (control_abs hE hG hA hf hx hy).trans_lt ht
  have hl := lt_min_iff.mp hb
  have k := (min_lt_iff.mp hl.1).resolve_left (lt_irrefl _)
  rw [min_eq_right k.le] at hl
  exact lt_of_mul_lt_mul_left ((div_lt_div_iff_of_pos_right
    (by positivity : 0 < 2*G)).mp hl.2) hp.le

/-- A finite cell budget rules out unbounded values, even though the jump
cost saturates. Cover the range of the cumulative control, not the displacement. -/
theorem bounded_samples (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hf : variationCost L E G A u S ≠ ∞) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ S ∩ Ioo 0 L, |u t| ≤ M := by
  let f := control L E G A u S
  let D := S ∩ Ioo 0 L
  have hp : 0 < strength E G A := by unfold strength; positivity
  have hr : f '' D ⊆ Icc 0 ((variationCost L E G A u S).toReal / G + L/(π*A)) := by
    rintro _ ⟨x,hx,rfl⟩
    have he : 0 ∈ history L E G A u S x := history_zero hx
    have hn := le_csSup (s := history L E G A u S x) ⟨_,history_bound hf x⟩ he
    have hu := csSup_le ⟨0,he⟩ (history_bound hf x)
    have hh := hx.2
    unfold f control
    exact ⟨add_nonneg (div_nonneg hn hG.le) (div_nonneg hh.1.le (by positivity)),
      add_le_add (div_le_div_of_nonneg_right hu hG.le)
        (div_le_div_of_nonneg_right hh.2.le (by positivity))⟩
  obtain ⟨t,ht,hf',hcover⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_Icc.totallyBounded.subset hr) 1 zero_lt_one
  choose! a ha he using (show ∀ r ∈ t, ∃ x ∈ D, f x = r from fun _ h => ht h)
  obtain ⟨B,hB⟩ := (hf'.image (fun r => |u (a r)|)).bddAbove
  refine ⟨2*G/strength E G A + |B|,by positivity,?_⟩
  intro x hx
  obtain ⟨r,hr,hf''⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem f hx))
  rw [Metric.mem_ball,← he r hr,Real.dist_eq] at hf''
  have hu := (control_abs hE hG hA hf (ha r hr) hx).trans_lt hf''
  have ha' := (min_lt_iff.mp hu).resolve_left (lt_irrefl _)
  rw [div_lt_iff₀ (by positivity),one_mul,mul_comm] at ha'
  have h' : |u (a r)| ≤ B := hB (mem_image_of_mem (fun r => |u (a r)|) hr)
  have hi := (lt_div_iff₀ hp).mpr ha'
  linarith [abs_sub_abs_le_abs_sub (u x) (u (a r)), h'.trans (le_abs_self _)]

end LeanPF.Gamma
