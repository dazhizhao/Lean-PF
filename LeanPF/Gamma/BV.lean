module

public import LeanPF.Gamma.Regulated
public import LeanPF.Gamma.Distortion
public import Mathlib.Order.Monotone.Extension

/-! # The effective domain of the essential partition energy is BV -/

@[expose] public section
namespace LeanPF.Gamma
open Real Set Filter MeasureTheory
open scoped ENNReal

variable {L E G A : ℝ} {u : ℝ → ℝ} {S : Set ℝ}

private theorem monotone_difference_bv {P Q : ℝ → ℝ} (hp : Monotone P) (hq : Monotone Q)
    (L : ℝ) : BoundedVariationOn (fun t => P t - Q t) (Icc 0 L) := by
  let T := fun x => P x + Q x
  have ht : Monotone T := fun _ _ h => add_le_add (hp h) (hq h)
  suffices eVariationOn (fun t => P t - Q t) (Icc 0 L) ≤ ENNReal.ofReal (T L - T 0) from
    (this.trans_lt ENNReal.ofReal_lt_top).ne
  apply iSup_le
  rintro ⟨n,x,hx,hr⟩
  have hs : (∑ i ∈ Finset.range n, edist (P (x (i+1)) - Q (x (i+1)))
      (P (x i) - Q (x i))) ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (T (x (i+1)) - T (x i)) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    have h := hx (Nat.le_succ i)
    unfold T
    rw [abs_le]
    constructor <;> linarith only [hp h, hq h]
  apply hs.trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (ht (hx (Nat.le_succ i)))),
    Finset.sum_range_sub (fun i => T (x i))]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub (ht (hr n).2) (ht (hr 0).1))

/-- A saturated cell can absorb an arbitrarily large displacement. Once a
bound M on the sampled representative has been obtained, the cumulative
truncated budget controls ordinary variation with an explicit factor. -/
theorem sample_increment (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hf : variationCost L E G A u S ≠ ∞) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ t ∈ S ∩ Ioo 0 L, |u t| ≤ M)
    {x y : ℝ} (hx : x ∈ S ∩ Ioo 0 L) (hy : y ∈ S ∩ Ioo 0 L) (h : x < y) :
    |u y - u x| ≤ max (2 * M) (2 * G / strength E G A) *
      (control L E G A u S y - control L E G A u S x) := by
  have hc := control_increment hE hG hA hf hx hy h
  have hp := effective_strength_pos hE hG hA
  let s := strength E G A * |u y - u x| / (2 * G)
  have hs : 0 ≤ s := by unfold s; positivity
  have hk : 0 ≤ max (2 * M) (2 * G / strength E G A) :=
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM).trans (le_max_left _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hc hk)
  rcases le_total 1 s with h | h
  · rw [min_eq_left h, mul_one]
    exact (abs_sub _ _).trans ((add_le_add (hm _ hy) (hm _ hx)).trans
      ((two_mul M).symm.le.trans (le_max_left _ _)))
  rw [min_eq_right h]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)
  unfold s
  field_simp
  exact le_rfl

private theorem sample_extension (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hf : variationCost L E G A u S ≠ ∞) :
    ∃ P Q : ℝ → ℝ, Monotone P ∧ Monotone Q ∧ EqOn (fun t => P t - Q t) u (S ∩ Ioo 0 L) := by
  obtain ⟨M,hM,hm⟩ := bounded_samples hE hG hA hf
  let D := S ∩ Ioo 0 L
  let K := max (2*M) (2*G / strength E G A)
  let H := (variationCost L E G A u S).toReal / G + L/(π*A)
  let T := fun t => K * control L E G A u S t
  have hK : 0 ≤ K := (show 0 ≤ 2*M by positivity).trans (le_max_left _ _)
  have hb (x : ℝ) (hx : x ∈ D) : T x ∈ Icc 0 (K*H) := by
    have he : 0 ∈ history L E G A u S x := history_zero hx
    have hn := le_csSup (s := history L E G A u S x) ⟨_,history_bound hf x⟩ he
    have hi := csSup_le ⟨0,he⟩ (history_bound hf x)
    unfold T control H
    exact ⟨mul_nonneg hK (add_nonneg (div_nonneg hn hG.le)
      (div_nonneg hx.2.1.le (by positivity))),
      mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hi hG.le)
        (div_le_div_of_nonneg_right hx.2.2.le (by positivity))) hK⟩
  have hi {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) (h : x ≤ y) :
      |u y - u x| ≤ T y - T x := by
    rcases h.eq_or_lt with h | h
    · subst y; simp
    unfold T
    rw [← mul_sub]
    exact sample_increment hE hG hA hf hM hm hx hy h
  have ht : MonotoneOn T D := fun _ hx _ hy h =>
    sub_nonneg.mp ((abs_nonneg _).trans (hi hx hy h))
  have hu : MonotoneOn (fun t => T t + u t) D := by
    intro x hx y hy h
    linarith only [(abs_le.mp (hi hx hy h)).1]
  obtain ⟨Q,hQ,hq⟩ := ht.exists_monotone_extension
    ⟨0, by rintro _ ⟨x,hx,rfl⟩; exact (hb x hx).1⟩
    ⟨K*H, by rintro _ ⟨x,hx,rfl⟩; exact (hb x hx).2⟩
  obtain ⟨P,hP,hp⟩ := hu.exists_monotone_extension (show BddBelow _ from ⟨-M, by
    rintro _ ⟨x,hx,rfl⟩
    exact le_add_of_nonneg_of_le (hb x hx).1 (abs_le.mp (hm x hx)).1⟩) ⟨K*H + M, by
      rintro _ ⟨x,hx,rfl⟩
      exact add_le_add (hb x hx).2 (abs_le.mp (hm x hx)).2⟩
  refine ⟨P,Q,hP,hQ,?_⟩
  intro x hx
  change P x - Q x = u x
  rw [← hp hx, ← hq hx]
  exact add_sub_cancel_left _ _

/-- A finite partition energy supplies a representative on the entire
closed rod. No pre-existing BV regularity of the quotient is assumed. -/
theorem partition_bv (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    {p : Field L} (hp : partition E G A p ≠ ∞) :
    ∃ u : ℝ → ℝ, BoundedVariationOn u (Icc 0 L) ∧ u =ᵐ[rod L] p := by
  obtain ⟨S,hS⟩ := iInf_lt_iff.mp (lt_top_iff_ne_top.mpr hp)
  obtain ⟨P,Q,hP,hQ,he⟩ := sample_extension hE hG hA hS.ne
  refine ⟨_, monotone_difference_bv hP hQ L, ?_⟩
  filter_upwards [S.property, ae_restrict_mem (μ := volume) (s := Icc 0 L) measurableSet_Icc,
    (countable_singleton (0 : ℝ)).ae_notMem (rod L), (countable_singleton L).ae_notMem (rod L)]
    with t ht h h₀ hL
  exact he ⟨ht,lt_of_le_of_ne h.1 (Ne.symm h₀),lt_of_le_of_ne h.2 hL⟩



private theorem fee_linear_bound (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    {a d : ℝ} (had : a < d) (U V : ℝ) :
    fee E G A a d U V ≤ strength E G A * |V - U| := by
  have hf := effective_strength_pos hE hG hA
  have hp : 0 ≤ strength E G A * |V-U| / (2 * G) := by positivity
  have hs := (sub_nonneg.mp (cost_surface_error
    (div_pos (sub_pos.mpr had) (by positivity : 0 < π * A)) hp).1).trans
      (surface_increment le_rfl hp)
  rw [surface_zero, zero_add, sub_zero] at hs
  apply (mul_le_mul_of_nonneg_left hs hG.le).trans_eq
  field_simp

/-- Every BV representative bounds the partition energy, even if its
pointwise values at isolated points give it excess variation. -/
theorem partition_le_variation (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    {p : Field L} (hp : u =ᵐ[rod L] p) :
    partition E G A p ≤ ENNReal.ofReal (strength E G A) * eVariationOn u (Icc 0 L) := by
  let D := {x | u x = p x}
  refine iInf_le_of_le (⟨D,hp⟩ : {s : Set ℝ // ∀ᵐ t ∂rod L, t ∈ s}) ?_
  apply iSup_le
  intro P
  have hm : MonotoneOn P.x (Iic P.n) := by
    intro i _ j hj hij
    have h : j ≤ P.n := hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (ih (by exact Nat.le_of_succ_le h) (by omega)).trans (P.step k h).le
  have hv := eVariationOn.sum_le_of_monotoneOn_Iic (f := u) hm
    (fun i h => Ioo_subset_Icc_self (P.inside i h))
  apply le_trans _ (mul_le_mul_right hv (ENNReal.ofReal (strength E G A)))
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
    ← ENNReal.ofReal_mul (effective_strength_pos hE hG hA).le, Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [show u (P.x i) = p (P.x i) from P.good i h.le,
    show u (P.x (i + 1)) = p (P.x (i + 1)) from P.good _ h]
  exact fee_linear_bound hE hG hA (P.step i h) _ _

/-- Exact domain equality. This does not presume the measure decomposition
of the distributional derivative or any formula for its three components. -/
theorem partition_finite_iff (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) (p : Field L) :
    partition E G A p ≠ ∞ ↔
      ∃ u : ℝ → ℝ, BoundedVariationOn u (Icc 0 L) ∧ u =ᵐ[rod L] p := by
  refine ⟨partition_bv hE hG hA, ?_⟩
  rintro ⟨u,hu,hp⟩
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu)
    (partition_le_variation hE hG hA hp)

theorem target_finite_iff (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) (p : State L) :
    target E G A p ≠ ∞ ↔ (∀ᵐ x ∂rod L, p.2 x = 1) ∧
      ∃ u : ℝ → ℝ, BoundedVariationOn u (Icc 0 L) ∧ u =ᵐ[rod L] p.1 := by
  by_cases hv : ∀ᵐ x ∂rod L, p.2 x = 1
  · rw [target, ite_eq_left hv, and_iff_right hv, partition_finite_iff hE hG hA]
  rw [target, ite_eq_right hv]
  simp only [ne_eq, not_true_eq_false, hv, false_and]

end LeanPF.Gamma
