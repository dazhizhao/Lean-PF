module

public import LeanPF.Gamma.Recovery
public import LeanPF.Gamma.ScaleSpace
public import LeanPF.Gamma.Degenerate
public import LeanPF.Gamma.Sequential

/-! Unconditional sequential Γ-convergence on the product of L¹ spaces.
All three scaling regimes use the physical energy, including nonadmissible pairs. -/

@[expose] public section
namespace LeanPF.Gamma
open Real MeasureTheory Set Filter
open scoped Topology ENNReal

variable {L E G A : ℝ} {b α : ℕ → ℝ}

private theorem real_level {r R : ℝ≥0∞} (h : r < R) :
    ∃ t : ℝ, 0 < t ∧ r < ENNReal.ofReal t ∧ ENNReal.ofReal t < R := by
  obtain ⟨s,hs,hR⟩ := exists_between h
  have ht := hR.trans_le le_top
  exact ⟨s.toReal,ENNReal.toReal_pos (ne_of_gt (bot_le.trans_lt hs)) ht.ne,
    by rwa [ENNReal.ofReal_toReal ht.ne],by rwa [ENNReal.ofReal_toReal ht.ne]⟩

theorem target_finite_info {p : State L} {R : ℝ≥0∞} (h : target E G A p < R) :
    (∀ᵐ x ∂rod L, p.2 x = 1) ∧ ∃ S : Set ℝ, (∀ᵐ x ∂rod L, x ∈ S) ∧
      variationCost L E G A p.1 S < R := by
  unfold target at h
  split at h
  · rename_i he
    obtain ⟨S,hs⟩ := iInf_lt_iff.mp h
    exact ⟨he,S.val,S.property,hs⟩
  · exact (not_lt_of_ge le_top h).elim

theorem positive_convergence (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hb : ∀ n, 0 < b n) (hp : ∀ n, 0 < α n)
    (ht : Tendsto b atTop (𝓝 0)) (ha : Tendsto α atTop (𝓝 A)) :
    Converges (fun n => phase (L := L) E G (b n) (α n)) (target E G A) := by
  refine ⟨fun _ _ hc => gamma_liminf hL hE hG hA hb hp ht ha hc,?_⟩
  intro p
  apply recovery_of_local
  intro ε hε R hR
  obtain ⟨t,ht',hlt,hgt⟩ := real_level hR
  obtain ⟨hv,S,hs,hf⟩ := target_finite_info hlt
  have he (P : Grid L S) : ∀ᶠ n in atTop, P.bill E G (α n) p.1 < t := by
    have hv' := le_iSup (fun P : Grid L S => ENNReal.ofReal (P.bill E G A p.1)) P
    have hbill := (ENNReal.ofReal_lt_ofReal_iff ht').mp (hv'.trans_lt hf)
    exact (P.bill_limit p.1 hE hG hA ha).eventually (gt_mem_nhds hbill)
  filter_upwards [local_upper hL hE hG hA hb hp ht hv hε ht' hs
    (hf.trans_le le_top).ne he] with n hn
  obtain ⟨q,hq,hf'⟩ := hn
  exact ⟨q,hq,hf'.trans hgt⟩

theorem restrict_variation {S T : Set ℝ} (h : S ⊆ T) (u : ℝ → ℝ) :
    variationCost L E G A u S ≤ variationCost L E G A u T := by
  apply iSup_le
  intro P
  let Q : Grid L T := ⟨P.n,P.x,P.inside,fun i hi => h (P.good i hi),P.step⟩
  exact le_iSup (fun P : Grid L T => ENNReal.ofReal (P.bill E G A u)) Q

/-- Countably many scales share one conull set. For a brittle upper bound
even the convergence of the scaling factors is unnecessary. -/
theorem brittle_recovery (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hb : ∀ n, 0 < b n) (hp : ∀ n, 0 < α n) (ht : Tendsto b atTop (𝓝 0))
    (p : State L) :
    ∃ P : ℕ → State L, Tendsto P atTop (𝓝 p) ∧
      limsup (fun n => phase E G (b n) (α n) (P n)) atTop ≤ family E G 0 p := by
  apply recovery_of_local (F := fun n => phase E G (b n) (α n))
  intro ε hε R hR
  obtain ⟨t,ht',hlt,hgt⟩ := real_level hR
  rw [family_zero] at hlt
  have h (n : ℕ) := target_finite_info (p := p) (A := α n)
    ((le_iSup (fun C : {C : ℝ // 0 < C} => target E G C.val p) ⟨α n,hp n⟩).trans_lt hlt)
  choose S hs hc using fun n => (h n).2
  let T := {x | ∀ n, x ∈ S n}
  have hg : ∀ᵐ x ∂rod L, x ∈ T := ae_all_iff.mpr hs
  have hu (n) : variationCost L E G (α n) p.1 T < ENNReal.ofReal t :=
    (restrict_variation (S := T) (T := S n) (fun _ ht => ht n) p.1).trans_lt (hc n)
  have hk (P : Grid L T) : ∀ᶠ n in atTop, P.bill E G (α n) p.1 < t :=
    .of_forall fun n => (ENNReal.ofReal_lt_ofReal_iff ht').mp
      ((le_iSup (fun P : Grid L T => ENNReal.ofReal (P.bill E G (α n) p.1)) P).trans_lt (hu n))
  filter_upwards [local_upper hL hE hG (hp 0) hb hp ht (h 0).1 hε ht' hg
    ((hu 0).trans_le le_top).ne hk] with n hn
  obtain ⟨q,hq,hf'⟩ := hn
  exact ⟨q,hq,hf'.trans hgt⟩

theorem brittle_convergence (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hb : ∀ n, 0 < b n) (hp : ∀ n, 0 < α n)
    (ht : Tendsto b atTop (𝓝 0)) (ha : Tendsto α atTop (𝓝 0)) :
    Converges (fun n => phase (L := L) E G (b n) (α n)) (family E G 0) := by
  refine ⟨?_,brittle_recovery hL hE hG hb hp ht⟩
  intro p P hc
  rw [family_zero]
  apply iSup_le
  intro c
  refine (gamma_liminf hL hE hG c.property hb (fun _ => c.property) ht
    tendsto_const_nhds hc).trans (liminf_le_liminf ?_)
  filter_upwards [ha.eventually (gt_mem_nhds c.property)] with n hn
  exact phase_antitone hL hE (hb n) (hp n) hn.le (P n)

theorem vanishing_convergence (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hb : ∀ n, 0 < b n) (hp : ∀ n, 0 < α n)
    (ht : Tendsto b atTop (𝓝 0)) (ha : Tendsto α atTop atTop) :
    Converges (fun n => phase (L := L) E G (b n) (α n)) (family E G ∞) := by
  constructor
  · intro p P hc
    by_cases hf : liminf (fun n => phase E G (b n) (α n) (P n)) atTop = ∞
    · rw [hf]; exact le_top
    rw [family_top E G p (liminf_fields hL hE hG hb hp ht hc hf).1]
    exact bot_le
  · intro p
    apply recovery_of_local
    intro ε hε R hR
    have hv : ∀ᵐ x ∂rod L, p.2 x = 1 := by
      by_contra h
      rw [family,ite_eq_left rfl,ite_eq_right h] at hR
      exact (not_lt_of_ge le_top hR).elim
    obtain ⟨t,ht',_,hgt⟩ := real_level hR
    filter_upwards [degenerate_recovery hL hE hG hb hp ht ha hv (lt_min hε ht')] with n hn
    obtain ⟨q,hq,hq'⟩ := hn
    exact ⟨q,(lt_min_iff.mp hq).1,(hq'.trans (ENNReal.ofReal_le_ofReal
      (min_le_right ε t))).trans_lt hgt⟩

end LeanPF.Gamma
