module

public import LeanPF.Gamma.Broken
public import LeanPF.Gamma.Glue
public import LeanPF.Gamma.Sampling

/-!
# Engineering competitors attaining every finite partition bill

A cell consists of an affine elastic stretch followed by one end jump.
The construction confines its values to the interval between the samples.
-/

@[expose] public section
namespace LeanPF.Gamma

open Set Filter Real MeasureTheory
open scoped ENNReal Topology

variable {L E G A a d r : ℝ} {S : Set ℝ} {u v : ℝ → ℝ}

private theorem sharp_length (h : Broken E G A a d u r) : a < d := by
  induction h with
  | piece h _ _ => exact h
  | jump _ _ ih => exact ih
  | split _ _ ih ik => exact ih.trans ik

theorem Broken.restrict_eq (h : Broken E G A a d u r) (hv : EqOn v u (Icc a d)) :
    Broken E G A a d v r := by
  have he := h.jump (hw := hv.mono Ico_subset_Icc_self)
  simpa [hv (right_mem_Icc.mpr (sharp_length h).le),surface_zero] using he

theorem Broken.intervalIntegrable (h : Broken E G A a d u r) :
    IntervalIntegrable u volume a d := by
  induction h with
  | piece _ h _ => exact h.continuousOn.intervalIntegrable
  | jump h hw ih =>
    apply ih.congr_uIoo
    rw [uIoo_of_lt (sharp_length h)]
    exact hw.symm.mono Ioo_subset_Ico_self
  | split _ _ ih ik => exact ih.trans ik

private theorem trace_split {U V f w : ℝ} (hG : 0 < G) (hf : 0 < f)
    (hw : w ∈ Icc (0 : ℝ) (f * |V - U| / (2 * G))) :
    ∃ T ∈ uIcc U V, f * |V - T| / (2 * G) = w ∧
      f * |T - U| / (2 * G) = f * |V - U| / (2 * G) - w := by
  let D := 2 * G * w / f
  have hd : 0 ≤ D := div_nonneg (mul_nonneg (by positivity) hw.1) hf.le
  have hd' : D ≤ |V - U| := by
    apply (div_le_iff₀ hf).mpr
    linarith only [(le_div_iff₀ (by positivity : 0 < 2 * G)).mp hw.2]
  have he : f * D / (2 * G) = w := by unfold D; field_simp
  rcases le_total U V with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd'
    refine ⟨V - D,mem_uIcc.mpr (Or.inl ⟨by linarith,by linarith⟩),?_,?_⟩
    · rwa [sub_sub_cancel,abs_of_nonneg hd]
    rw [abs_of_nonneg (by linarith : 0 ≤ V - D - U), abs_of_nonneg (sub_nonneg.mpr h)]
    rw [← he]
    ring
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at hd'
  refine ⟨V + D,mem_uIcc.mpr (Or.inr ⟨by linarith,by linarith⟩),?_,?_⟩
  · rwa [show V - (V + D) = -D by ring,abs_neg,abs_of_nonneg hd]
  rw [abs_of_nonpos (by linarith : V + D - U ≤ 0), abs_of_nonpos (sub_nonpos.mpr h)]
  rw [← he]
  ring

private theorem stretch_price (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (had : a < d) (Y : ℝ) :
    E / 2 * ((d - a) * (Y * (1 / (d - a))) ^ 2) =
      G * ((strength E G A * |Y| / (2 * G)) ^ 2 / ((d - a) / (π * A))) := by
  have hp := Real.pi_pos
  have hl := sub_pos.mpr had
  unfold strength
  rw [div_pow,mul_pow,mul_pow (sqrt _),Real.sq_sqrt (by positivity),sq_abs]
  field_simp

/-- One elastic segment and its right jump realize the exact interval cost. -/
theorem sharp_piece (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (had : a < d) (U V : ℝ) :
    ∃ u, Broken E G A a d u (fee E G A a d U V) ∧ u a = U ∧ u d = V ∧
      ∀ x ∈ Icc a d, u x ∈ uIcc U V := by
  let l := (d - a) / (π * A)
  let s := strength E G A * |V - U| / (2 * G)
  have hf : 0 < strength E G A := by unfold strength; positivity
  have hl : 0 < l := div_pos (sub_pos.mpr had) (by positivity)
  have hs : 0 ≤ s := by unfold s; positivity
  obtain ⟨hw,he⟩ := opening_optimal hl hs
  obtain ⟨T,hT,hjump,hstretch⟩ := trace_split hG hf hw
  let v (x : ℝ) := U + (T - U) * ((x - a) / (d - a))
  let u (x : ℝ) := if x < d then v x else V
  have hv : ContDiff ℝ 1 v := by unfold v; fun_prop
  have hp : Broken E G A a d v (E / 2 * ∫ x in a..d, deriv v x ^ 2) :=
    .piece had hv.contDiffOn.absolutelyContinuousOnInterval
      (((hv.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _)
  have hu : EqOn u v (Ico a d) := fun _ hx => ite_eq_left hx.2
  have hV : u d = V := by simp [u]
  refine ⟨u,?_,by simp [u,had,v],hV,?_⟩
  · have hj := hp.jump hu
    have hd : v d = T := by simp [v,(sub_pos.mpr had).ne']
    have hder (x : ℝ) : deriv v x = (T - U) * (1 / (d - a)) :=
      ((((hasDerivAt_id' x).sub_const a).div_const (d - a)).const_mul (T - U)).const_add U
        |>.deriv
    simp_rw [hder] at hj
    rw [hV,hd,hjump,intervalIntegral.integral_const,smul_eq_mul,
      stretch_price hE hG hA had,hstretch,← mul_add] at hj
    unfold fee
    rw [← he]
    exact hj
  intro x hx
  rcases hx.2.eq_or_lt with h|h
  · rw [h,hV]
    exact right_mem_uIcc
  rw [hu ⟨hx.1,h⟩]
  apply uIcc_subset_uIcc_left hT
  have ht := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr had).le
  have ht' := (div_le_one (sub_pos.mpr had)).mpr (by linarith : x - a ≤ d - a)
  rw [← segment_eq_uIcc]
  refine ⟨1 - (x - a) / (d - a),(x - a) / (d - a),sub_nonneg.mpr ht',ht,by ring,?_⟩
  unfold v
  simp only [smul_eq_mul]
  ring

private theorem zero_piece (had : a < d) (U : ℝ) :
    Broken E G A a d (fun _ => U) 0 := by
  have h : ContDiff ℝ 1 (fun _ : ℝ => U) := contDiff_const
  have h' := Broken.piece (E := E) (G := G) (A := A) had
    h.contDiffOn.absolutelyContinuousOnInterval
    (((h.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _)
  simpa using h'

private theorem node_order (P : Grid L S) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.n) :
    P.x i ≤ P.x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih => exact (ih (by omega)).trans (P.step n hj).le

private theorem sharp_prefix (P : Grid L S) (f : ℝ → ℝ)
    (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) (n : ℕ) (hn : n ≤ P.n) :
    ∃ u, Broken E G A 0 (P.x n) u
        (∑ i ∈ Finset.range n, fee E G A (P.x i) (P.x (i+1)) (f (P.x i)) (f (P.x (i+1)))) ∧
      (∀ i < n, ∀ t ∈ Icc (P.x i) (P.x (i+1)),
        u t ∈ uIcc (f (P.x i)) (f (P.x (i+1)))) ∧
      (∀ t ∈ Icc 0 (P.x 0), u t = f (P.x 0)) ∧ u (P.x n) = f (P.x n) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    exact ⟨_,zero_piece (P.inside 0 hn).1 (f (P.x 0)),by simp,fun _ _ => rfl,rfl⟩
  | succ n ih =>
    have hn' := Nat.le_of_lt hn
    have hstep := P.step n hn
    obtain ⟨u,hu,hcl,hleft,he⟩ := ih hn'
    obtain ⟨v,hv,ha,hd,hclip⟩ := sharp_piece hE hG hA hstep (f (P.x n)) (f (P.x (n+1)))
    have hl := joinAt_left 0 (P.x n) u v
    have hr := joinAt_right (P.x (n+1)) (he.trans ha.symm)
    rw [Finset.sum_range_succ]
    refine ⟨_,(hu.restrict_eq hl).split (hv.restrict_eq hr),?_,?_,
      (hr (right_mem_Icc.mpr hstep.le)).trans hd⟩
    · intro i hi t ht
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with heq|hi'
      · subst i
        rw [hr ht]
        exact hclip t ht
      have ht' : t ∈ Icc 0 (P.x n) :=
        ⟨(P.inside i (by omega)).1.le.trans ht.1,ht.2.trans (node_order P hi' hn')⟩
      rw [hl ht']
      exact hcl i hi' t ht
    intro t ht
    exact (hl ⟨ht.1,ht.2.trans (node_order P (Nat.zero_le _) hn')⟩).trans (hleft t ht)

/-- The exact engineering bill on a finite grid, without boundary charges. -/
theorem Grid.sharp_interpolant (P : Grid L S) (f : ℝ → ℝ)
    (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) {δ : ℝ} (h₀ : P.x 0 < δ)
    (hL : L - P.x P.n < δ) (hstep : ∀ i < P.n, P.x (i + 1) - P.x i < δ) :
    ∃ u, Broken E G A 0 L u (P.bill E G A f) ∧ Bracket L S f u δ := by
  obtain ⟨u,hu,hclip,hleft,he⟩ := sharp_prefix P f hE hG hA P.n le_rfl
  have hl := joinAt_left 0 (P.x P.n) u (fun _ => f (P.x P.n))
  have hr := joinAt_right (U := fun _ => f (P.x P.n)) L he
  have h := (hu.restrict_eq hl).split
    ((zero_piece (P.inside P.n le_rfl).2 (f (P.x P.n))).restrict_eq hr)
  rw [add_zero] at h
  refine ⟨_,h,P.bracket h₀ hL hstep ?_ ?_ (fun _ hx => hr hx)⟩
  · intro i hi t ht
    have ht' : t ∈ Icc 0 (P.x P.n) :=
      ⟨(P.inside i hi.le).1.le.trans ht.1, ht.2.trans (node_order P hi le_rfl)⟩
    rw [hl ht']
    exact hclip i hi t ht
  intro t ht
  exact (hl ⟨ht.1,ht.2.trans (node_order P (Nat.zero_le _) le_rfl)⟩).trans (hleft t ht)

/-- An arbitrary strict upper bound on the essential partition cost can be
met by a sharp competitor in every L¹ neighborhood of the given field. -/
theorem sharp_recover {p : Field L}
    (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    {ε : ℝ} (hε : 0 < ε) {R : ℝ≥0∞} (hr : partition E G A p < R) :
    ∃ q : Field L, dist q p < ε ∧ sharp E G A q < R := by
  obtain ⟨S,hS⟩ := iInf_lt_iff.mp hr
  have hf : variationCost L E G A p S.val ≠ ∞ := (hS.trans_le le_top).ne
  obtain ⟨δ,hδ,hc⟩ := sample_close hE hG hA S.property hf hε
  obtain ⟨P,h₀,hL',hstep⟩ := fine_grid hL S.property δ hδ
  obtain ⟨u,hu,hu'⟩ := P.sharp_interpolant p hE hG hA h₀ hL' hstep
  have hi : Integrable u (rod L) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mp hu.intervalIntegrable
  let q : Field L := hi.toL1 u
  have hq : u =ᵐ[rod L] q := hi.coeFn_toL1.symm
  refine ⟨q,?_,?_⟩
  · rw [l1_dist (v := p) hq (Filter.EventuallyEq.refl _ _)]
    exact hc u hi hu'
  have hbill : ENNReal.ofReal (P.bill E G A p) ≤ variationCost L E G A p S.val :=
    le_iSup (fun T : Grid L S.val => ENNReal.ofReal (T.bill E G A p)) P
  exact lt_of_le_of_lt (iInf_le_of_le u (iInf_le_of_le _ (iInf_le_of_le hu
    (iInf_le_of_le hq hbill)))) hS

end LeanPF.Gamma
