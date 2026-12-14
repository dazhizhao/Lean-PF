module

public import LeanPF.Gamma.Partition

/-! # Fine interior partitions on an arbitrary conull set -/

@[expose] public section
namespace LeanPF.Gamma
open Set MeasureTheory Filter
open scoped ENNReal

variable {L : ℝ} {S : Set ℝ}

/-- Every nonempty open subinterval of the rod contains a permitted node.
No measurability assumption on S is necessary. -/
theorem good_interior (hs : ∀ᵐ t ∂rod L, t ∈ S) {a d : ℝ}
    (ha : 0 ≤ a) (had : a < d) (hd : d ≤ L) :
    ∃ t ∈ Ioo a d, t ∈ S := by
  have hi : Ioo a d ⊆ Icc 0 L :=
    fun _ h => ⟨ha.trans h.1.le, h.2.le.trans hd⟩
  apply Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume)
  · rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr had)).ne'
  exact (ae_mono (Measure.restrict_mono hi le_rfl)) hs

/-- Pick one point of S inside each uniform bin of width less than ε/2. -/
theorem fine_grid (hL : 0 < L) (hs : ∀ᵐ t ∂rod L, t ∈ S) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Grid L S, P.x 0 < ε ∧ L - P.x P.n < ε ∧
      ∀ i < P.n, P.x (i + 1) - P.x i < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * L / ε)
  let h := L / ((n : ℝ) + 1)
  have hp : 0 < h := by unfold h; positivity
  have hd : ((n : ℝ) + 1) * h = L := mul_div_cancel₀ _ (by positivity)
  have he : 2 * h < ε := by
    have h₁ : 2 * L < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    unfold h
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  have hb (i : ℕ) (hi : i ≤ n) : ((i : ℝ) + 1) * h ≤ L := by
    apply le_trans _ hd.le
    exact mul_le_mul_of_nonneg_right (add_le_add_left (by exact_mod_cast hi) _) hp.le
  have pick (i : ℕ) : ∃ t, i ≤ n →
      t ∈ Ioo ((i : ℝ) * h) (((i : ℝ) + 1) * h) ∧ t ∈ S := by
    by_cases hi : i ≤ n
    · obtain ⟨t,ht⟩ := good_interior hs (by positivity) (by linarith : (i : ℝ) * h < _)
        (hb i hi)
      exact ⟨t, fun _ => ht⟩
    exact ⟨0, fun h => (hi h).elim⟩
  choose x hx using pick
  have hi (i : ℕ) (hi : i ≤ n) : x i ∈ Ioo 0 L :=
    ⟨lt_of_le_of_lt (by positivity) (hx i hi).1.1, (hx i hi).1.2.trans_le (hb i hi)⟩
  have hm (i : ℕ) (h' : i < n) : x i < x (i+1) := by
    have h₁ := (hx i h'.le).1.2
    have h₂ := (hx (i+1) h').1.1
    push_cast at h₂
    exact h₁.trans h₂
  refine ⟨⟨n,x,hi,fun i h => (hx i h).2,hm⟩, ?_, ?_, ?_⟩
  · change x 0 < ε
    have h₀ := (hx 0 (Nat.zero_le _)).1.2
    simp only [Nat.cast_zero, zero_add, one_mul] at h₀
    linarith
  · change L - x n < ε
    linarith [(hx n le_rfl).1.1]
  · intro i hi'
    change x (i+1) - x i < ε
    have h₁ := (hx i hi'.le).1.1
    have h₂ := (hx (i+1) hi').1.2
    push_cast at h₂
    linarith

private theorem enclosed_cell {x : ℕ → ℝ} {t : ℝ} (h₀ : x 0 < t)
    {n : ℕ} (hn : t ≤ x n) : ∃ i < n, t ∈ Icc (x i) (x (i+1)) := by
  induction n with
  | zero => exact (h₀.not_ge hn).elim
  | succ n ih =>
    rcases le_total (x n) t with h | h
    · exact ⟨n, Nat.lt_succ_self _, h, hn⟩
    obtain ⟨i,hi,ht⟩ := ih h
    exact ⟨i, Nat.lt_succ_of_lt hi, ht⟩

theorem Grid.bracket (P : Grid L S) {ε : ℝ} {u w : ℝ → ℝ} (h₀ : P.x 0 < ε)
    (hL : L - P.x P.n < ε) (hstep : ∀ i < P.n, P.x (i + 1) - P.x i < ε)
    (hclip : ∀ i < P.n, ∀ t ∈ Icc (P.x i) (P.x (i + 1)),
      u t ∈ uIcc (w (P.x i)) (w (P.x (i + 1))))
    (hl : ∀ t ∈ Icc 0 (P.x 0), u t = w (P.x 0))
    (hr : ∀ t ∈ Icc (P.x P.n) L, u t = w (P.x P.n)) :
    ∀ t ∈ Icc 0 L, ∃ a ∈ S ∩ Ioo 0 L, ∃ d ∈ S ∩ Ioo 0 L,
      |a - t| < ε ∧ |d - t| < ε ∧ u t ∈ uIcc (w a) (w d) := by
  intro t ht
  have good (i : ℕ) (hi : i ≤ P.n) : P.x i ∈ S ∩ Ioo 0 L := ⟨P.good i hi, P.inside i hi⟩
  rcases le_or_gt t (P.x 0) with h | h
  · have h₁ : |P.x 0 - t| < ε := by
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [ht.1]
    have h₂ := good 0 (Nat.zero_le _)
    exact ⟨_, h₂, _, h₂, h₁, h₁, by rw [hl _ ⟨ht.1,h⟩]; exact left_mem_uIcc⟩
  rcases le_total (P.x P.n) t with hd | hd
  · have h₁ : |P.x P.n - t| < ε := by
      rw [abs_of_nonpos (sub_nonpos.mpr hd)]
      linarith [ht.2]
    have h₂ := good P.n le_rfl
    exact ⟨_, h₂, _, h₂, h₁, h₁, by rw [hr _ ⟨hd,ht.2⟩]; exact left_mem_uIcc⟩
  obtain ⟨i,hi,ht'⟩ := enclosed_cell h hd
  refine ⟨_,good i hi.le, _,good (i+1) hi, ?_, ?_, hclip i hi t ht'⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr ht'.1)]
    linarith [ht'.2, hstep i hi]
  rw [abs_of_nonneg (sub_nonneg.mpr ht'.2)]
  linarith [ht'.1, hstep i hi]

end LeanPF.Gamma
