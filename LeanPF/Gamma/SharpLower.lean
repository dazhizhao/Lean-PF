module

public import LeanPF.Gamma.Broken

/-! # Every finite sharp competitor dominates the essential partition energy

The control is the cumulative elastic cost on intact pieces plus the charged
jumps. It need not be continuous. In particular, a grid point coinciding with
a junction uses the right-continuous value of the given displacement.
-/

@[expose] public section

namespace LeanPF.Gamma

open Real MeasureTheory Set Filter
open scoped ENNReal Topology

variable {E G A a c d L r : ℝ} {u : ℝ → ℝ}

private theorem cost_plus_jump {l s t : ℝ} (hl : 0 < l) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cost l (s + t) ≤ cost l s + surface t := by
  obtain ⟨hw, he⟩ := opening_optimal hl hs
  refine (cost_le_split hl (add_nonneg hs ht) (add_nonneg hw.1 ht)).trans ?_
  rw [add_sub_add_right_eq_sub, ← he, add_assoc]
  exact add_le_add le_rfl (surface_subadditive hw.1 ht)

private theorem separation_triangle (hG : 0 < G) (U V W : ℝ) :
    strength E G A * |W - U| / (2 * G) ≤
      strength E G A * |V - U| / (2 * G) + strength E G A * |W - V| / (2 * G) := by
  rw [← add_div, ← mul_add, add_comm |V - U|]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_sub_le W V U) (Real.sqrt_nonneg _)) (by positivity)

/-- Accounting for an extra jump at the right endpoint of one interval. -/
theorem fee_jump (hG : 0 < G) (hA : 0 < A) (had : a < d) (U V W : ℝ) :
    fee E G A a d U W ≤ fee E G A a d U V +
      G * surface (strength E G A * |W - V| / (2 * G)) := by
  have hl := div_pos (sub_pos.mpr had) (show 0 < π * A by positivity)
  unfold fee
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hG.le
  exact (cost_mono hl (by unfold strength; positivity)
    (separation_triangle hG U V W)).trans
    (cost_plus_jump hl (by unfold strength; positivity) (by unfold strength; positivity))

/-- Triangle inequality with different physical lengths on the two subintervals. -/
theorem fee_refine (hG : 0 < G) (hA : 0 < A) (hac : a < c) (hcd : c < d) (U V W : ℝ) :
    fee E G A a d U W ≤ fee E G A a c U V + fee E G A c d V W := by
  have hl := div_pos (sub_pos.mpr hac) (show 0 < π * A by positivity)
  have hm := div_pos (sub_pos.mpr hcd) (show 0 < π * A by positivity)
  unfold fee
  rw [← mul_add, show (d-a)/(π*A) = (c-a)/(π*A) + (d-c)/(π*A) by ring]
  apply mul_le_mul_of_nonneg_left _ hG.le
  exact (cost_mono (add_pos hl hm) (by unfold strength; positivity)
    (separation_triangle hG U V W)).trans
    (cost_subadditive hl hm (by unfold strength; positivity) (by unfold strength; positivity))

/-- On a continuous piece, the phase lower bound at constant integrity is the
required estimate on the sharp elastic cost. -/
theorem fee_piece (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) (had : a < d)
    (h : AbsolutelyContinuousOnInterval u a d)
    (hi : IntervalIntegrable (fun x => deriv u x ^ 2) volume a d) :
    fee E G A a d (u a) (u d) ≤ E/2 * ∫ x in a..d, deriv u x ^ 2 := by
  have ha : Admissible a d u (fun _ => 1) := by
    refine ⟨by intro x _; simp,h,?_,hi,?_⟩
    · exact (contDiff_const (n := 1) (𝕜 := ℝ)).contDiffOn.absolutelyContinuousOnInterval
    · simp
  have hf := ha.cell_bound_intact hE hG zero_lt_one hA had rfl rfl
  simpa only [fee, strength, density, deriv_const, one_pow, sub_self, zero_div,
    mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, div_one, mul_one,
    intervalIntegral.integral_const_mul] using hf

/-- A cumulative budget controls every subinterval, including those crossing
several jumps or starting exactly at a junction. -/
theorem Broken.control (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (h : Broken E G A a d u r) :
    a < d ∧ ∃ V : ℝ → ℝ, V d - V a ≤ r ∧
      ∀ x y, a ≤ x → x < y → y ≤ d → fee E G A x y (u x) (u y) ≤ V y - V x := by
  induction h with
  | @piece a d u had hu hi =>
    let V := fun t => E / 2 * ∫ x in a..t, deriv u x ^ 2
    refine ⟨had, V, by simp [V], ?_⟩
    intro x y hax hxy hyd
    have hs : uIcc x y ⊆ uIcc a d := by
      rw [uIcc_of_le hxy.le, uIcc_of_le had.le]
      exact Icc_subset_Icc hax hyd
    have hl : uIcc a x ⊆ uIcc a d := by
      rw [uIcc_of_le hax, uIcc_of_le had.le]
      exact Icc_subset_Icc le_rfl (hxy.le.trans hyd)
    refine (fee_piece hE hG hA hxy (hu.mono hs) (hi.mono_set hs)).trans ?_
    unfold V
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set hl) (hi.mono_set hs)]
    exact le_of_eq (by ring)
  | @jump a d u w r h hw ih =>
    obtain ⟨had, V, hv, bound⟩ := ih
    let j := G * surface (strength E G A * |w d - u d| / (2 * G))
    let W := fun t => if t = d then V d + j else V t
    refine ⟨had, W, ?_, ?_⟩
    · change W d - W a ≤ r + j
      simp only [W, ite_eq_left, ite_eq_right had.ne]
      linarith
    intro x y hax hxy hyd
    have hxd := hxy.trans_le hyd
    rw [hw ⟨hax,hxd⟩, show W x = V x from ite_eq_right hxd.ne]
    rcases hyd.eq_or_lt with rfl | hlt
    · refine (fee_jump hG hA hxy (u x) (u y) (w y)).trans ?_
      change fee E G A x y (u x) (u y) + j ≤ W y - V x
      rw [show W y = V y + j from ite_eq_left rfl]
      linarith only [bound x y hax hxy le_rfl]
    · rw [hw ⟨hax.trans hxy.le,hlt⟩, show W y = V y from ite_eq_right hlt.ne]
      exact bound x y hax hxy hyd
  | @split a c d u r s h k ih ik =>
    obtain ⟨hac, V, hv, left⟩ := ih
    obtain ⟨hcd, W, hw, right⟩ := ik
    let T := fun t => if t ≤ c then V t else V c + (W t - W c)
    have tl (t : ℝ) (ht : t ≤ c) : T t = V t := ite_eq_left ht
    have tr (t : ℝ) (ht : c ≤ t) : T t = V c + (W t - W c) := by
      rcases ht.eq_or_lt with rfl | hlt
      · simp [T]
      exact ite_eq_right (not_le.mpr hlt)
    refine ⟨hac.trans hcd, T, ?_, ?_⟩
    · rw [tr d hcd.le, tl a hac.le]
      linarith
    intro x y hax hxy hyd
    by_cases hy : y ≤ c
    · rw [tl x (hxy.le.trans hy), tl y hy]
      exact left x y hax hxy hy
    have hcy := lt_of_not_ge hy
    rw [tr y hcy.le]
    rcases lt_or_ge x c with hx | hx
    · rw [tl x hx.le]
      exact (fee_refine hG hA hx hcy (u x) (u c) (u y)).trans (by
        linarith only [left x c hax hx le_rfl, right c y le_rfl hcy hyd])
    rw [tr x hx]
    linarith only [right x y hx hxy hyd]

/-- Only grid points in a set of full measure are needed. No value of a chosen
L¹ representative at a prescribed point enters the conclusion. -/
theorem sharp_lower (_hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    {p : Field L} (h : Broken E G A 0 L u r) (he : u =ᵐ[rod L] p) :
    partition E G A p ≤ ENNReal.ofReal r := by
  obtain ⟨_, V, hv, bound⟩ := h.control hE hG hA
  let S := {x | u x = p x}
  refine iInf_le_of_le (⟨S, he⟩ : {s : Set ℝ // ∀ᵐ t ∂rod L, t ∈ s}) ?_
  apply iSup_le
  intro P
  let W := fun i => V (P.x i)
  have eq (i : ℕ) (hi : i ≤ P.n) : p (P.x i) = u (P.x i) := Eq.symm (P.good i hi)
  have step (i : ℕ) (hi : i < P.n) :
      fee E G A (P.x i) (P.x (i+1)) (p (P.x i)) (p (P.x (i+1))) ≤ W (i+1) - W i := by
    rw [eq i hi.le, eq (i+1) hi]
    exact bound _ _ (P.inside i hi.le).1.le (P.step i hi) (P.inside (i+1) hi).2.le
  have ends (i : ℕ) (hi : i ≤ P.n) : V 0 ≤ W i ∧ W i ≤ V L := by
    obtain ⟨ha, hd⟩ := P.inside i hi
    exact ⟨sub_nonneg.mp ((fee_nonneg hE hG hA ha _ _).trans
      (bound _ _ le_rfl ha hd.le)), sub_nonneg.mp ((fee_nonneg hE hG hA hd _ _).trans
      (bound _ _ ha.le hd le_rfl))⟩
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (Finset.sum_le_sum (s := Finset.range P.n)
    (fun i hi => step i (Finset.mem_range.mp hi))) ?_
  rw [Finset.sum_range_sub]
  exact (sub_le_sub (ends P.n le_rfl).2 (ends 0 (Nat.zero_le _)).1).trans hv

theorem partition_le_sharp (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (p : Field L) : partition E G A p ≤ sharp E G A p := by
  unfold sharp
  exact le_iInf fun _ => le_iInf fun _ => le_iInf fun h => le_iInf fun he =>
    sharp_lower hL hE hG hA h he

end LeanPF.Gamma
