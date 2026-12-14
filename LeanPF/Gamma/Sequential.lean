module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Data.Nat.Find

/-! # Sequential Γ-convergence on metric spaces

The two local criteria make it possible to use a different recovery construction
at each accuracy and to resample the energies along any map tending to infinity.
-/

@[expose] public section

namespace LeanPF.Gamma

open Set Filter
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X] {F : ℕ → X → ℝ≥0∞} {J K : X → ℝ≥0∞}
  {p : X} {r : ℝ≥0∞}

/-- Both inequalities refer to the same sequence of energies. -/
def Converges (F : ℕ → X → ℝ≥0∞) (J : X → ℝ≥0∞) : Prop :=
  (∀ p (P : ℕ → X), Tendsto P atTop (𝓝 p) → J p ≤ liminf (fun n => F n (P n)) atTop) ∧
  (∀ p, ∃ P : ℕ → X, Tendsto P atTop (𝓝 p) ∧ limsup (fun n => F n (P n)) atTop ≤ J p)

/-- Select one point at every index. The finest attainable accuracy among the first
n levels tends to infinity because every fixed level is eventually attainable. -/
theorem recovery_of_local
    (h : ∀ ε : ℝ, 0 < ε → ∀ R : ℝ≥0∞, r < R →
      ∀ᶠ n in atTop, ∃ q, dist q p < ε ∧ F n q < R) :
    ∃ P : ℕ → X, Tendsto P atTop (𝓝 p) ∧ limsup (fun n => F n (P n)) atTop ≤ r := by
  classical
  rcases eq_or_lt_of_le (le_top : r ≤ ∞) with htop | hr
  · exact ⟨fun _ => p, tendsto_const_nhds, htop.symm ▸ le_top⟩
  obtain ⟨ε, _, hε, hε0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨R, _, hR, hRr⟩ := exists_seq_strictAnti_tendsto' hr
  let feasible := fun n k : ℕ => ∃ q, dist q p < ε k ∧ F n q < R k
  have fixed (k : ℕ) : ∀ᶠ n in atTop, feasible n k := h _ (hε k) _ (hR k).1
  let level := fun n => Nat.findGreatest (feasible n) n
  have high : Tendsto level atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop k, fixed k] with n hn hn' using
      Nat.le_findGreatest hn hn'
  have good : ∀ᶠ n in atTop, feasible n (level n) :=
    (fixed 0).mono fun n hn => Nat.findGreatest_spec (Nat.zero_le n) hn
  let P := fun n => if hq : feasible n (level n) then hq.choose else p
  have selected : ∀ᶠ n in atTop, dist (P n) p < ε (level n) ∧ F n (P n) < R (level n) := by
    filter_upwards [good] with n hn
    rw [show P n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  refine ⟨P, Metric.tendsto_nhds.mpr ?_, (limsup_le_iff).2 ?_⟩
  · intro δ hδ
    filter_upwards [selected, (hε0.comp high).eventually (gt_mem_nhds hδ)] with n hn hd
    exact hn.1.trans hd
  · intro S hS
    filter_upwards [selected, (hRr.comp high).eventually (gt_mem_nhds hS)] with n hn hs
    exact hn.2.trans hs

theorem recovery_iff_local :
    (∃ P : ℕ → X, Tendsto P atTop (𝓝 p) ∧ limsup (fun n => F n (P n)) atTop ≤ r) ↔
    ∀ ε : ℝ, 0 < ε → ∀ R : ℝ≥0∞, r < R →
      ∀ᶠ n in atTop, ∃ q, dist q p < ε ∧ F n q < R := by
  refine ⟨?_, recovery_of_local⟩
  rintro ⟨P, hP, hF⟩ ε hε R hR
  filter_upwards [Metric.tendsto_nhds.mp hP ε hε,
    eventually_lt_of_limsup_lt (hF.trans_lt hR)] with n hn hn' using ⟨P n, hn, hn'⟩

/-- The sequential lower bound is equivalent to a bound on a fixed ball
for all sufficiently large indices, for every strictly smaller target. -/
theorem lower_iff_local :
    (∀ P : ℕ → X, Tendsto P atTop (𝓝 p) → r ≤ liminf (fun n => F n (P n)) atTop) ↔
    ∀ R : ℝ≥0∞, R < r → ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n in atTop, ∀ q, dist q p < ε → R < F n q := by
  classical
  constructor
  · intro h R hR
    by_contra bad
    obtain ⟨ε, _, hε, hε0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    have fail (k : ℕ) : ∃ n ≥ k, ∃ q, dist q p < ε k ∧ F n q ≤ R := by
      by_contra! hn
      exact bad ⟨ε k, hε k, eventually_atTop.mpr ⟨k, hn⟩⟩
    choose N hN q hq hF using fail
    let P := fun n => if hn : n ∈ range N then q hn.choose else p
    have hP : Tendsto P atTop (𝓝 p) := by
      refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
      obtain ⟨k, hk⟩ := eventually_atTop.mp (hε0.eventually (gt_mem_nhds hδ))
      obtain ⟨m, hm⟩ := ((finite_Iio k).image N).bddAbove
      filter_upwards [eventually_gt_atTop m] with n hn
      dsimp only [P]
      split
      · rename_i hi
        have hl : k ≤ hi.choose := by
          by_contra! hlt
          exact hn.not_ge (hm ⟨hi.choose, hlt, hi.choose_spec⟩)
        exact (hq _).trans (hk _ hl)
      · simpa using hδ
    obtain ⟨k, hk⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf (hR.trans_le (h P hP)))
    have hi : N k ∈ range N := ⟨k, rfl⟩
    have he := hk (N k) (hN k)
    rw [show P (N k) = q hi.choose from dite_eq_left hi] at he
    have hb := hF hi.choose
    rw [hi.choose_spec] at hb
    exact he.not_ge hb
  · intro h P hP
    refine (le_liminf_iff).2 fun R hR => ?_
    obtain ⟨ε, hε, hb⟩ := h R hR
    filter_upwards [hb, Metric.tendsto_nhds.mp hP ε hε] with n hn hn' using hn _ hn'

theorem Converges.unique (h : Converges F J) (k : Converges F K) : J = K := by
  funext p
  apply le_antisymm
  · obtain ⟨P, hP, hK⟩ := k.2 p
    exact (h.1 p P hP).trans
      ((liminf_le_limsup (u := fun n => F n (P n)) (f := atTop)).trans hK)
  · obtain ⟨P, hP, hJ⟩ := h.2 p
    exact (k.1 p P hP).trans
      ((liminf_le_limsup (u := fun n => F n (P n)) (f := atTop)).trans hJ)

/-- The indices can repeat or be unordered, provided they tend to infinity. -/
theorem Converges.reindex (h : Converges F J) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Converges (fun n => F (φ n)) J := by
  constructor
  · intro p
    apply lower_iff_local.mpr
    intro R hR
    obtain ⟨ε, hε, hεF⟩ := lower_iff_local.mp (h.1 p) R hR
    exact ⟨ε, hε, hφ.eventually hεF⟩
  · intro p
    obtain ⟨P, hP, hK⟩ := h.2 p
    exact ⟨P ∘ φ, hP.comp hφ,
      (hφ.limsup_comp_le_limsup (u := fun n => F n (P n))).trans hK⟩

theorem Converges.subseq (h : Converges F J) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Converges (fun n => F (φ n)) J := h.reindex hφ.tendsto_atTop

end LeanPF.Gamma
