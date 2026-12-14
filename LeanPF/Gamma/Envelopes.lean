module

public import LeanPF.Gamma.Sequential

/-!
# Oscillating parameters and sequential Γ-envelopes

Only convergence on cofinal reindexings with convergent parameters is assumed.
No pointwise continuity of the limiting family is needed.
-/

@[expose] public section
namespace LeanPF.Gamma

open Set Filter
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X] {F : ℕ → X → ℝ≥0∞}
  {J : ℝ≥0∞ → X → ℝ≥0∞} {a : ℕ → ℝ≥0∞}

def Compatible (F : ℕ → X → ℝ≥0∞) (J : ℝ≥0∞ → X → ℝ≥0∞) (a : ℕ → ℝ≥0∞) : Prop :=
  ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop → ∀ c, Tendsto (a ∘ ψ) atTop (𝓝 c) →
    Converges (fun n => F (ψ n)) (J c)

noncomputable def gammaLower (F : ℕ → X → ℝ≥0∞) (p : X) : ℝ≥0∞ :=
  ⨅ P : ℕ → X, ⨅ _ : Tendsto P atTop (𝓝 p), liminf (fun n => F n (P n)) atTop

noncomputable def gammaUpper (F : ℕ → X → ℝ≥0∞) (p : X) : ℝ≥0∞ :=
  ⨅ P : ℕ → X, ⨅ _ : Tendsto P atTop (𝓝 p), limsup (fun n => F n (P n)) atTop

theorem Compatible.reindex (h : Compatible F J a) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : Compatible (fun n => F (φ n)) J (a ∘ φ) :=
  fun ψ hψ c hc => h (φ ∘ ψ) (hφ.comp hψ) c hc

/-- Injectivity is needed only for the converse implication.
No monotonicity assumption enters the convergence criterion. -/
theorem Compatible.converges_iff (h : Compatible F J a) (hi : Function.Injective J)
    (R : X → ℝ≥0∞) :
    Converges F R ↔ ∃ c, Tendsto a atTop (𝓝 c) ∧ R = J c := by
  constructor
  · intro hR
    obtain ⟨ψ,hψ,hψ'⟩ := exists_seq_tendsto_liminf (u := a) (f := atTop)
    obtain ⟨φ,hφ,hφ'⟩ := exists_seq_tendsto_limsup (u := a) (f := atTop)
    have h₁ := (hR.reindex hψ').unique (h ψ hψ' _ hψ)
    have h₂ := (hR.reindex hφ').unique (h φ hφ' _ hφ)
    exact ⟨_,tendsto_of_liminf_eq_limsup rfl (hi (h₂.symm.trans h₁)),h₁⟩
  rintro ⟨c,hc,rfl⟩
  exact h id tendsto_id c hc

/-- Every strict subsequence can be tested directly on its scalar parameters. -/
theorem Compatible.subsequence_iff (h : Compatible F J a) (hi : Function.Injective J)
    (R : X → ℝ≥0∞) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Converges (fun n => F (φ n)) R ↔ ∃ c, Tendsto (a ∘ φ) atTop (𝓝 c) ∧ R = J c :=
  (h.reindex hφ.tendsto_atTop).converges_iff hi R

theorem Compatible.cluster_iff (h : Compatible F J a) (hi : Function.Injective J)
    (R : X → ℝ≥0∞) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Converges (fun n => F (φ n)) R) ↔
      ∃ c, MapClusterPt c atTop a ∧ R = J c := by
  constructor
  · rintro ⟨φ,hφ,hR⟩
    obtain ⟨c,hc,he⟩ := (h.subsequence_iff hi R hφ).mp hR
    exact ⟨c,MapClusterPt.of_comp hφ.tendsto_atTop hc.mapClusterPt,he⟩
  rintro ⟨c,hc,rfl⟩
  obtain ⟨φ,hφ,he⟩ := hc.tendsto_subseq
  exact ⟨φ,hφ,h φ hφ.tendsto_atTop c he⟩

/-- Restriction to a cofinal reindexing can only increase the lower envelope. -/
theorem gammaLower_reindex {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (p : X) :
    gammaLower F p ≤ gammaLower (fun n => F (φ n)) p := by
  have he : ∀ P : ℕ → X, Tendsto P atTop (𝓝 p) →
      gammaLower F p ≤ liminf (fun n => F n (P n)) atTop :=
    fun P hP => iInf_le_of_le P (iInf_le_of_le hP le_rfl)
  refine le_iInf fun P => le_iInf fun hP => ?_
  suffices ∀ Q : ℕ → X, Tendsto Q atTop (𝓝 p) →
      gammaLower F p ≤ liminf (fun n => F (φ n) (Q n)) atTop from this P hP
  apply lower_iff_local.mpr
  intro R hR
  obtain ⟨ε,hε,hb⟩ := lower_iff_local.mp he R hR
  exact ⟨ε,hε,hφ.eventually hb⟩

theorem gammaUpper_reindex {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (p : X) :
    gammaUpper (fun n => F (φ n)) p ≤ gammaUpper F p := by
  refine le_iInf fun P => le_iInf fun hP => ?_
  exact iInf_le_of_le (P ∘ φ) (iInf_le_of_le (hP.comp hφ)
    (hφ.limsup_comp_le_limsup (u := fun n => F n (P n))))

theorem Converges.lower_eq {R : X → ℝ≥0∞} (h : Converges F R) : gammaLower F = R := by
  funext p
  obtain ⟨P,hP,hr⟩ := h.2 p
  exact le_antisymm (iInf_le_of_le P (iInf_le_of_le hP (le_trans liminf_le_limsup hr)))
    (le_iInf fun Y => le_iInf (h.1 p Y))

theorem Converges.upper_eq {R : X → ℝ≥0∞} (h : Converges F R) : gammaUpper F = R := by
  funext p
  obtain ⟨P,hP,hr⟩ := h.2 p
  exact le_antisymm (iInf_le_of_le P (iInf_le_of_le hP hr))
    (le_iInf fun Y => le_iInf fun hY => (h.1 p Y hY).trans liminf_le_limsup)

/-- The lower envelope uses the largest cluster value of the parameter. -/
theorem Compatible.lower_eq (h : Compatible F J a) (hj : Antitone J) :
    gammaLower F = J (limsup a atTop) := by
  funext p
  apply le_antisymm
  · obtain ⟨φ,hφ,hφ'⟩ := exists_seq_tendsto_limsup (u := a) (f := atTop)
    exact (gammaLower_reindex (F := F) hφ' p).trans (congrFun (h φ hφ' _ hφ).lower_eq p).le
  refine le_iInf fun P => le_iInf fun hP => ?_
  let e := fun n => F n (P n)
  obtain ⟨ψ,hψ,hψ'⟩ := exists_seq_tendsto_liminf (u := e) (f := atTop)
  obtain ⟨φ,hφ,hφ'⟩ := exists_seq_tendsto_limsup (u := a ∘ ψ) (f := atTop)
  have hlow := (h (ψ ∘ φ) (hψ'.comp hφ') _ hφ).1 p (P ∘ (ψ ∘ φ))
    (hP.comp (hψ'.comp hφ'))
  exact (hj (hψ'.limsup_comp_le_limsup (u := a)) p).trans
    (hlow.trans (hψ.comp hφ').liminf_eq.le)

/-- A single recovery sequence for the upper envelope is obtained by first
checking local feasibility. Infinitely many infeasible indices would themselves
have a convergent parameter subsequence with a smaller or equal limit energy. -/
theorem Compatible.upper_recovery (h : Compatible F J a) (hj : Antitone J) (p : X) :
    ∃ P : ℕ → X, Tendsto P atTop (𝓝 p) ∧
      limsup (fun n => F n (P n)) atTop ≤ J (liminf a atTop) p := by
  apply recovery_of_local
  intro ε hε R hR
  by_contra bad
  have hb (k : ℕ) : ∃ n ≥ k, ¬∃ q, dist q p < ε ∧ F n q < R := by
    by_contra! h'
    exact bad (eventually_atTop.mpr ⟨k,h'⟩)
  choose ψ hψ hbad using hb
  have ht : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ tendsto_id
  obtain ⟨φ,hφ,hφ'⟩ := exists_seq_tendsto_liminf (u := a ∘ ψ) (f := atTop)
  have hc := h (ψ ∘ φ) (ht.comp hφ') _ hφ
  have hR' := (hj (ht.liminf_le_liminf_comp (u := a)) p).trans_lt hR
  obtain ⟨k,hk⟩ := (recovery_iff_local.mp (hc.2 p) ε hε R hR').exists
  exact hbad (φ k) hk

/-- The upper envelope uses the smallest cluster value of the parameter. -/
theorem Compatible.upper_eq (h : Compatible F J a) (hj : Antitone J) :
    gammaUpper F = J (liminf a atTop) := by
  funext p
  apply le_antisymm
  · obtain ⟨P,hP,hR⟩ := h.upper_recovery hj p
    exact iInf_le_of_le P (iInf_le_of_le hP hR)
  obtain ⟨φ,hφ,hφ'⟩ := exists_seq_tendsto_liminf (u := a) (f := atTop)
  exact (congrFun (h φ hφ' _ hφ).upper_eq p).ge.trans (gammaUpper_reindex hφ' p)

end LeanPF.Gamma
