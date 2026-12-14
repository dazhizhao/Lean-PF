module

public import LeanPF.Gamma.Energy

/-! # Exact concatenation of admissible rods with matching traces -/

@[expose] public section
namespace LeanPF.Gamma
open Set MeasureTheory Filter
open scoped Topology

variable {E G b A a c d : ℝ} {u v U V : ℝ → ℝ}

/-- The two fundamental theorems of calculus give absolute continuity of
the joined function, using c as a common base point for both primitives. -/
theorem ac_trans (hac : a < c) (hcd : c < d)
    (h₁ : AbsolutelyContinuousOnInterval u a c) (h₂ : AbsolutelyContinuousOnInterval u c d) :
    AbsolutelyContinuousOnInterval u a d := by
  have hc : c ∈ uIcc a d := by
    rw [uIcc_of_le (hac.trans hcd).le]
    exact ⟨hac.le, hcd.le⟩
  have hi := h₁.intervalIntegrable_deriv.trans h₂.intervalIntegrable_deriv
  have hk : AbsolutelyContinuousOnInterval (fun _ => u c) a d :=
    (contDiff_const (c := u c)).contDiffOn.absolutelyContinuousOnInterval
  apply ((hi.absolutelyContinuousOnInterval_intervalIntegral hc).add hk).congr
  intro t ht
  have hct : AbsolutelyContinuousOnInterval u c t := by
    rcases uIcc_subset_uIcc_union_uIcc (b := c) ht with hl | hr
    · exact h₁.symm.mono (uIcc_subset_uIcc_left (by rwa [uIcc_comm]))
    · exact h₂.mono (uIcc_subset_uIcc_left hr)
  simp only [Pi.add_apply, hct.integral_deriv_eq_sub, sub_add_cancel]

private theorem on_interior (had : a < d) (hu : EqOn u U (Icc a d))
    {x : ℝ} (hx : x ∈ uIoo a d) : u =ᶠ[𝓝 x] U := by
  rw [uIoo_of_lt had] at hx
  exact mem_of_superset (Icc_mem_nhds hx.1 hx.2) fun _ h => hu h

theorem Admissible.congr (h : Admissible a d u v) (had : a < d)
    (hu : EqOn u U (Icc a d)) (hv : EqOn v V (Icc a d)) :
    Admissible a d U V where
  range x hx := by rw [← hv hx]; exact h.range x hx
  acU := h.acU.congr (by rwa [uIcc_of_le had.le])
  acV := h.acV.congr (by rwa [uIcc_of_le had.le])
  sqU := h.sqU.congr_uIoo fun _ hx => congrArg (· ^ 2) (on_interior had hu hx).deriv_eq
  sqV := h.sqV.congr_uIoo fun _ hx => congrArg (· ^ 2) (on_interior had hv hx).deriv_eq

theorem density_congr (had : a < d) (hu : EqOn u U (Icc a d)) (hv : EqOn v V (Icc a d)) :
    (∫ t in a..d, density E G b A u v t) = ∫ t in a..d, density E G b A U V t := by
  apply intervalIntegral.integral_congr_uIoo
  intro t ht
  have eu := on_interior had hu ht
  have ev := on_interior had hv ht
  unfold density
  rw [eu.deriv_eq, ev.deriv_eq, ev.eq_of_nhds]

noncomputable def joinAt (c : ℝ) (u U : ℝ → ℝ) (t : ℝ) :=
  if t ≤ c then u t else U t

theorem joinAt_left (a c : ℝ) (u U : ℝ → ℝ) : EqOn (joinAt c u U) u (Icc a c) :=
  fun _ ht => ite_eq_left ht.2

theorem joinAt_right (d : ℝ) (h : u c = U c) : EqOn (joinAt c u U) U (Icc c d) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with he | he
  · subst t
    simpa [joinAt] using h
  exact ite_eq_right he.not_ge

theorem glue_two (hb : 0 < b) (hA : 0 < A) (hac : a < c) (hcd : c < d)
    (h₁ : Admissible a c u v) (h₂ : Admissible c d U V)
    (hu : u c = U c) (hv : v c = V c) :
    Admissible a d (joinAt c u U) (joinAt c v V) ∧
    (∫ t in a..d, density E G b A (joinAt c u U) (joinAt c v V) t) =
      (∫ t in a..c, density E G b A u v t) + ∫ t in c..d, density E G b A U V t := by
  have ul := joinAt_left a c u U
  have vl := joinAt_left a c v V
  have ur := joinAt_right d hu
  have vr := joinAt_right d hv
  have hl := h₁.congr hac ul.symm vl.symm
  have hr := h₂.congr hcd ur.symm vr.symm
  refine ⟨⟨?_, ac_trans hac hcd hl.acU hr.acU, ac_trans hac hcd hl.acV hr.acV,
    hl.sqU.trans hr.sqU, hl.sqV.trans hr.sqV⟩, ?_⟩
  · intro t ht
    rcases le_total t c with h | h
    · exact hl.range t ⟨ht.1,h⟩
    exact hr.range t ⟨h,ht.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hl.integrable hac hb hA E G)
    (hr.integrable hcd hb hA E G), density_congr hac ul vl, density_congr hcd ur vr]

/-- One piece with specified end traces, displacement confinement, and cost budget. -/
def Segment (E G b A a d U V P Q M : ℝ) : Prop :=
  ∃ u v, Admissible a d u v ∧ u a = U ∧ u d = V ∧ v a = P ∧ v d = Q ∧
    (∀ x ∈ Icc a d, u x ∈ uIcc U V) ∧ (∫ x in a..d, density E G b A u v x) ≤ M

theorem Segment.join {U V W P Q R M N : ℝ}
    (h₁ : Segment E G b A a c U V P Q M) (h₂ : Segment E G b A c d V W Q R N)
    (hb : 0 < b) (hA : 0 < A) (hac : a < c) (hcd : c < d) (hv : V ∈ uIcc U W) :
    Segment E G b A a d U W P R (M + N) := by
  obtain ⟨u,v,h₁,ua,uc,va,vc,hl,el⟩ := h₁
  obtain ⟨p,q,h₂,pc,pd,qc,qd,hr,er⟩ := h₂
  have hs := uc.trans pc.symm
  have ht := vc.trans qc.symm
  obtain ⟨h,he⟩ := glue_two (E := E) (G := G) hb hA hac hcd h₁ h₂ hs ht
  refine ⟨_,_,h, (joinAt_left a c u p (left_mem_Icc.mpr hac.le)).trans ua,
    (joinAt_right d hs (right_mem_Icc.mpr hcd.le)).trans pd,
    (joinAt_left a c v q (left_mem_Icc.mpr hac.le)).trans va,
    (joinAt_right d ht (right_mem_Icc.mpr hcd.le)).trans qd, ?_,
    he.trans_le (add_le_add el er)⟩
  intro t hx
  rcases le_total t c with h | h
  · have hl' : t ∈ Icc a c := ⟨hx.1,h⟩
    rw [joinAt_left a c u p hl']
    exact uIcc_subset_uIcc_left hv (hl t hl')
  have hr' : t ∈ Icc c d := ⟨h,hx.2⟩
  rw [joinAt_right d hs hr']
  exact uIcc_subset_uIcc_right hv (hr t hr')



theorem constant_intact (a d z E G b A : ℝ) :
    Admissible a d (fun _ => z) (fun _ => 1) ∧
      (∫ t in a..d, density E G b A (fun _ => z) (fun _ => 1) t) = 0 := by
  refine ⟨⟨fun _ _ => ⟨zero_le_one, le_rfl⟩,
    (contDiff_const (c := z)).contDiffOn.absolutelyContinuousOnInterval,
    (contDiff_const (c := (1 : ℝ))).contDiffOn.absolutelyContinuousOnInterval,
    ?_, ?_⟩, ?_⟩
  · simp only [deriv_const]
    exact intervalIntegrable_const
  · simp only [deriv_const]
    exact intervalIntegrable_const
  · simp [density]

variable {x w C : ℕ → ℝ} {n : ℕ}

private theorem nodes_le_final (hm : ∀ i < n, x i < x (i + 1)) :
    ∀ i ≤ n, x i ≤ x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro i hi
    rcases eq_or_lt_of_le hi with h | h
    · rw [h]
    exact (ih (fun j hj => hm j (by omega)) i (by omega)).trans (hm n (by omega)).le

private theorem glue_prefix (hb : 0 < b) (hA : 0 < A) (hx : 0 < x 0)
    (hm : ∀ i < n, x i < x (i + 1))
    (hs : ∀ i < n, Segment E G b A (x i) (x (i + 1)) (w i) (w (i + 1)) 1 1 (C i)) :
    ∃ u v, Admissible 0 (x n) u v ∧
      (∀ i < n, ∀ t ∈ Icc (x i) (x (i + 1)), u t ∈ uIcc (w i) (w (i + 1))) ∧
      (∀ t ∈ Icc 0 (x 0), u t = w 0) ∧ u (x n) = w n ∧ v (x n) = 1 ∧
      (∫ t in (0 : ℝ)..x n, density E G b A u v t) ≤ ∑ i ∈ Finset.range n, C i := by
  induction n with
  | zero =>
    obtain ⟨h,he⟩ := constant_intact 0 (x 0) (w 0) E G b A
    exact ⟨_,_,h, by simp, fun _ _ => rfl, rfl, rfl, by simp [he]⟩
  | succ n ih =>
    have hm' : ∀ i < n, x i < x (i + 1) := fun i hi => hm i (by omega)
    have hp := hx.trans_le (nodes_le_final hm' 0 (Nat.zero_le _))
    have hlast := hm n (by omega)
    obtain ⟨u,v,h₁,hclip,hl,hu,hv,hcost⟩ := ih hm' (fun i hi => hs i (by omega))
    obtain ⟨p,q,h₂,hp₀,hp₁,hq₀,hq₁,hclip',hcost'⟩ := hs n (by omega)
    have hu' := hu.trans hp₀.symm
    have hv' := hv.trans hq₀.symm
    obtain ⟨h,he⟩ := glue_two (E := E) (G := G) hb hA hp hlast h₁ h₂ hu' hv'
    refine ⟨_,_,h, ?_, ?_,
      (joinAt_right _ hu' (right_mem_Icc.mpr hlast.le)).trans hp₁,
      (joinAt_right _ hv' (right_mem_Icc.mpr hlast.le)).trans hq₁, ?_⟩
    · intro i hi t ht
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h | h
      · subst i
        rw [joinAt_right _ hu' ht]
        exact hclip' t ht
      have hi' : 0 < x i := by
        apply hx.trans_le
        exact nodes_le_final (n := i) (fun j hj => hm' j (by omega)) 0 (Nat.zero_le _)
      have ht' : t ∈ Icc 0 (x n) :=
        ⟨hi'.le.trans ht.1, ht.2.trans (nodes_le_final hm' _ h)⟩
      rw [joinAt_left 0 (x n) u p ht']
      exact hclip i h t ht
    · intro t ht
      have ht' := ht.2.trans (nodes_le_final hm' 0 (Nat.zero_le _))
      exact (joinAt_left 0 (x n) u p ⟨ht.1,ht'⟩).trans (hl t ht)
    · rw [he, Finset.sum_range_succ]
      exact add_le_add hcost hcost'

/-- Glue any finite number of pieces and extend both ends by intact constants.
The case n=0 is the single constant field on the rod. -/
theorem glue_finite {L : ℝ} (hb : 0 < b) (hA : 0 < A)
    (hx : 0 < x 0) (hL : x n < L) (hm : ∀ i < n, x i < x (i + 1))
    (hs : ∀ i < n, Segment E G b A (x i) (x (i + 1)) (w i) (w (i + 1)) 1 1 (C i)) :
    ∃ u v, Admissible 0 L u v ∧
      (∀ i < n, ∀ t ∈ Icc (x i) (x (i + 1)), u t ∈ uIcc (w i) (w (i + 1))) ∧
      (∀ t ∈ Icc 0 (x 0), u t = w 0) ∧ (∀ t ∈ Icc (x n) L, u t = w n) ∧
      (∫ t in (0 : ℝ)..L, density E G b A u v t) ≤ ∑ i ∈ Finset.range n, C i := by
  have hp := hx.trans_le (nodes_le_final hm 0 (Nat.zero_le _))
  obtain ⟨u,v,h₁,hclip,hl,hu,hv,hcost⟩ := glue_prefix hb hA hx hm hs
  obtain ⟨h₂,he₂⟩ := constant_intact (x n) L (w n) E G b A
  obtain ⟨h,he⟩ := glue_two (E := E) (G := G) hb hA hp hL h₁ h₂ hu hv
  refine ⟨_,_,h, ?_, ?_, fun _ ht => joinAt_right (U := fun _ => w n) L hu ht, ?_⟩
  · intro i hi t ht
    have hi' : 0 < x i := by
      apply hx.trans_le
      exact nodes_le_final (n := i) (fun j hj => hm j (by omega)) 0 (Nat.zero_le _)
    have ht' : t ∈ Icc 0 (x n) :=
      ⟨hi'.le.trans ht.1, ht.2.trans (nodes_le_final hm _ hi)⟩
    rw [joinAt_left 0 (x n) u _ ht']
    exact hclip i hi t ht
  · intro t ht
    have ht' := ht.2.trans (nodes_le_final hm 0 (Nat.zero_le _))
    exact (joinAt_left 0 (x n) u _ ⟨ht.1,ht'⟩).trans (hl t ht)
  · rwa [he, he₂, add_zero]

end LeanPF.Gamma
