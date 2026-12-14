module

public import LeanPF.Gamma.ScaleSpace
public import LeanPF.Gamma.Probe

/-! # Explicit Griffith cost on essential partitions

For a fixed grid, sufficiently small positive scales already give exactly the
brittle bill. No uniform lower bound on the spacing of *all* grids is needed.
-/

@[expose] public section
namespace LeanPF.Gamma
open Real Set Filter MeasureTheory
open scoped ENNReal Topology

variable {L E G A x y : ℝ} {S : Set ℝ}

/-- Pay for the intact affine strain or for one complete break. -/
noncomputable def griffithFee (E G x y U V : ℝ) :=
  min (E * (V - U) ^ 2 / (2 * (y - x))) G

noncomputable def Grid.griffithBill (P : Grid L S) (E G : ℝ) (u : ℝ → ℝ) :=
  ∑ i ∈ Finset.range P.n, griffithFee E G (P.x i) (P.x (i+1)) (u (P.x i)) (u (P.x (i+1)))

open Classical in
noncomputable def griffith (E G : ℝ) (p : State L) : ℝ≥0∞ :=
  if ∀ᵐ t ∂rod L, p.2 t = 1 then
    ⨅ S : {S : Set ℝ // ∀ᵐ t ∂rod L, t ∈ S},
      ⨆ P : Grid L S.val, ENNReal.ofReal (P.griffithBill E G p.1)
  else ∞

private theorem griffith_units (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hxy : x < y) (U V : ℝ) :
    G * ((strength E G A * |V - U| / (2 * G)) ^ 2 / ((y - x) / (π * A))) =
    E * (V - U) ^ 2 / (2 * (y - x)) := by
  have hd := sub_pos.mpr hxy
  unfold strength
  rw [div_pow, mul_pow, sq_sqrt (by positivity), sq_abs]
  field_simp

theorem fee_le_griffith (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hxy : x < y) (U V : ℝ) : fee E G A x y U V ≤ griffithFee E G x y U V := by
  have hl := div_pos (sub_pos.mpr hxy) (show 0 < π * A by positivity)
  have hs : 0 ≤ strength E G A * |V - U| / (2 * G) := by unfold strength; positivity
  rw [griffithFee, ← griffith_units hE hG hA hxy U V]
  exact le_min (mul_le_mul_of_nonneg_left (cost_le_elastic hl hs) hG.le)
    (mul_le_of_le_one_right hG.le (cost_le_one hl hs))

theorem fee_eq_griffith (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hxy : x < y) (h : π * A ≤ y - x) (U V : ℝ) :
    fee E G A x y U V = griffithFee E G x y U V := by
  have hl := (one_le_div (show 0 < π * A by positivity)).mpr h
  rw [fee, cost, ite_eq_right (not_lt.mpr hl), mul_min_of_nonneg _ _ hG.le,
    griffith_units hE hG hA hxy U V, mul_one, griffithFee]

theorem Grid.eventually_griffithBill (P : Grid L S) (hE : 0 < E) (hG : 0 < G)
    {α : ℕ → ℝ} (hα : ∀ n, 0 < α n) (ha : Tendsto α atTop (𝓝 0)) (u : ℝ → ℝ) :
    ∀ᶠ n in atTop, P.bill E G (α n) u = P.griffithBill E G u := by
  have ht := ha.const_mul π
  rw [mul_zero] at ht
  have he : ∀ᶠ n in atTop, ∀ i ∈ Finset.range P.n, π * α n < P.x (i+1) - P.x i :=
    (eventually_all_finset _).mpr fun i hi =>
      ht.eventually (gt_mem_nhds (sub_pos.mpr (P.step i (Finset.mem_range.mp hi))))
  filter_upwards [he] with n hn
  exact Finset.sum_congr rfl fun i hi => fee_eq_griffith hE hG (hα n)
    (P.step i (Finset.mem_range.mp hi)) (hn i hi).le _ _

theorem target_le_griffith (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) (p : State L) :
    target E G A p ≤ griffith E G p := by
  unfold target griffith
  split
  · apply iInf_mono
    intro S
    apply iSup_mono
    intro P
    exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i hi =>
      fee_le_griffith hE hG hA (P.step i (Finset.mem_range.mp hi)) _ _)
  exact le_rfl

/-- The zero endpoint of the compactified scale family is exactly the
Griffith partition functional, even if the displacement is not BV. -/
theorem family_zero_eq_griffith (hE : 0 < E) (hG : 0 < G) (p : State L) :
    family E G 0 p = griffith E G p := by
  rw [family_zero]
  refine le_antisymm (iSup_le fun C => target_le_griffith hE hG C.2 p) ?_
  by_cases hp : ∀ᵐ t ∂rod L, p.2 t = 1
  · rw [griffith, ite_eq_left hp]
    by_contra! h
    obtain ⟨R, hlo, hhi⟩ := exists_between h
    obtain ⟨α, _, hα, ha⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    have hset (n : ℕ) : ∃ S : Set ℝ, (∀ᵐ t ∂rod L, t ∈ S) ∧
        variationCost L E G (α n) p.1 S < R := by
      have hu := (le_iSup (fun C : {C : ℝ // 0 < C} => target E G C.val p)
        ⟨α n, hα n⟩).trans_lt hlo
      rw [target, ite_eq_left hp, partition] at hu
      obtain ⟨S, hs⟩ := iInf_lt_iff.mp hu
      exact ⟨S.val, S.property, hs⟩
    choose S hs hc using hset
    let T := {t | ∀ n, t ∈ S n}
    have hT : ∀ᵐ t ∂rod L, t ∈ T := ae_all_iff.mpr hs
    apply hhi.not_ge
    refine iInf_le_of_le (⟨T,hT⟩ : {s : Set ℝ // ∀ᵐ t ∂rod L, t ∈ s}) ?_
    apply iSup_le
    intro P
    obtain ⟨n, hn⟩ := (P.eventually_griffithBill hE hG hα ha p.1).exists
    let Q : Grid L (S n) := ⟨P.n,P.x,P.inside,fun i hi => P.good i hi n,P.step⟩
    rw [← hn]
    exact (le_iSup (fun Q : Grid L (S n) => ENNReal.ofReal (Q.bill E G (α n) p.1)) Q).trans
      (hc n).le
  · refine le_iSup_of_le (⟨1,one_pos⟩ : {C : ℝ // 0 < C}) ?_
    rw [target, ite_eq_right hp]
    exact le_top

theorem griffith_jump (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) {r : ℝ} (hr : 0 < r) :
    griffith E G (jumpState L r) = ENNReal.ofReal G := by
  rw [← family_zero_eq_griffith hE hG, family_zero, jump_supremum hL hE hG hr]

/-- The threshold location need not be a grid point. A conull subset
contains points on either side of it, as close as the elastic cutoff requires. -/
theorem griffith_single_jump {p : State L} {c U V : ℝ} (hE : 0 < E) (hG : 0 < G)
    (hc : c ∈ Ioo 0 L) (hUV : U ≠ V)
    (hv : ∀ᵐ t ∂rod L, p.2 t = 1) (hu : ∀ᵐ t ∂rod L, p.1 t = if t < c then U else V) :
    griffith E G p = ENNReal.ofReal G := by
  rw [griffith, ite_eq_left hv]
  apply le_antisymm
  · let T := {t | p.1 t = if t < c then U else V}
    refine iInf_le_of_le (⟨T,hu⟩ : {s : Set ℝ // ∀ᵐ t ∂rod L, t ∈ s}) ?_
    apply iSup_le
    intro P
    let W := fun i => if P.x i < c then 0 else G
    have hz (i : ℕ) (hi : i ≤ P.n) :
        p.1 (P.x i) = if P.x i < c then U else V := P.good i hi
    have step (i : ℕ) (hi : i < P.n) :
        griffithFee E G (P.x i) (P.x (i+1)) (p.1 (P.x i)) (p.1 (P.x (i+1))) ≤
        W (i+1) - W i := by
      rw [hz i hi.le, hz _ hi]
      unfold W griffithFee
      rcases lt_or_ge (P.x i) c with h | h
      · rcases lt_or_ge (P.x (i+1)) c with h' | h'
        · simp [h,h']
        rw [ite_eq_left h, ite_eq_right (not_lt.mpr h'), ite_eq_right (not_lt.mpr h'),
          ite_eq_left h, sub_zero]
        exact min_le_right _ _
      simp [not_lt.mpr h, not_lt.mpr (h.trans (P.step i hi).le)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (Finset.sum_le_sum (s := Finset.range P.n)
      (fun i hi => step i (Finset.mem_range.mp hi))) ?_
    rw [Finset.sum_range_sub]
    unfold W
    split_ifs <;> linarith
  apply le_iInf
  intro S
  let δ := E * (V - U) ^ 2 / (4 * G)
  have hδ : 0 < δ := div_pos (mul_pos hE (sq_pos_of_ne_zero (sub_ne_zero.mpr hUV.symm)))
    (by positivity)
  let T := {t | t ∈ S.val ∧ p.1 t = if t < c then U else V}
  have hT : ∀ᵐ t ∂rod L, t ∈ T := S.property.and hu
  obtain ⟨a, ha, ha'⟩ := good_interior hT (le_max_left 0 (c-δ))
    (max_lt hc.1 (sub_lt_self c hδ)) hc.2.le
  obtain ⟨d, hd, hd'⟩ := good_interior hT hc.1.le
    (lt_min hc.2 (lt_add_of_pos_right c hδ)) (min_le_left L (c+δ))
  have had := ha.2.trans hd.1
  have ha0 := (le_max_left _ _).trans_lt ha.1
  have hdL := hd.2.trans_le (min_le_left _ _)
  let P : Grid L S.val := {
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
  refine le_iSup_of_le P ?_
  have hlu : p.1 a = U := ha'.2.trans (ite_eq_left ha.2)
  have hru : p.1 d = V := hd'.2.trans (ite_eq_right hd.1.not_gt)
  have hb : d - a ≤ 2 * δ := by
    linarith [(le_max_right _ _).trans_lt ha.1, hd.2.trans_le (min_le_right _ _)]
  have he : G ≤ E * (V - U) ^ 2 / (2 * (d - a)) := by
    rw [le_div_iff₀ (mul_pos two_pos (sub_pos.mpr had))]
    unfold δ at hb
    field_simp at hb
    linarith
  simp only [P, Grid.griffithBill, Finset.sum_range_one, ite_true, Nat.zero_add,
    one_ne_zero, ite_false, hlu, hru, griffithFee, min_eq_right he, le_refl]

end LeanPF.Gamma
