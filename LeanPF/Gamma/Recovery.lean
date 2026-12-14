module

public import LeanPF.Gamma.Sampling
public import LeanPF.Gamma.Saturation
public import LeanPF.Gamma.Band

/-! Construction on a fixed grid. The exact partial band, an affine elastic
segment and a zero-integrity plateau cover all possible cell costs. -/

@[expose] public section
namespace LeanPF.Gamma
open Real Set Filter MeasureTheory
open scoped ENNReal Topology

variable {E G A L b : ℝ} {S : Set ℝ}

theorem cell_recovery {a d U V η : ℝ} (hE : 0 < E) (hG : 0 < G) (hb : 0 < b) (hA : 0 < A)
    (fit : π * b < d - a) (hη : 0 < η) :
    Segment E G b A a d U V 1 1 (fee E G A a d U V + η) := by
  let l := (d-a)/(π*A)
  let s := strength E G A * |V-U|/(2*G)
  have hd := sub_pos.mp ((mul_pos pi_pos hb).trans fit)
  have increase : Segment E G b A a d U V 1 1 (G * cost l s) →
      Segment E G b A a d U V 1 1 (fee E G A a d U V + η) := by
    rintro ⟨u,v,h,a₁,a₂,a₃,a₄,a₅,he⟩
    exact ⟨u,v,h,a₁,a₂,a₃,a₄,a₅,he.trans (le_add_of_nonneg_right hη.le)⟩
  by_cases h : cost l s = 1
  · exact cell_saturated hG hb hA fit h hη
  apply increase
  by_cases he : cost l s = s^2/l
  · exact cell_elastic hE hG hb hA hd rfl rfl he
  have hs : l < s ∧ s < 1 := by
    unfold cost at h he
    split_ifs at h he <;> grind
  exact cell_band hE hG hb hA hd fit.le rfl rfl hs.1 hs.2

theorem Grid.recover {δ r : ℝ} (P : Grid L S) (hE : 0 < E) (hG : 0 < G)
    (hb : 0 < b) (hA : 0 < A) (u : ℝ → ℝ)
    (h₀ : P.x 0 < δ) (hL : L - P.x P.n < δ)
    (hd : ∀ i < P.n, P.x (i + 1) - P.x i < δ)
    (fit : ∀ i < P.n, π * b < P.x (i + 1) - P.x i) (hr : P.bill E G A u < r) :
    ∃ w : Pair, Admissible 0 L w.1 w.2 ∧ Bracket L S u w.1 δ ∧ raw L E G b A w < r := by
  let η := (r - P.bill E G A u) / ((P.n:ℝ) + 1)
  have he : 0 < η := div_pos (sub_pos.mpr hr) (by positivity)
  let C := fun i => fee E G A (P.x i) (P.x (i + 1)) (u (P.x i)) (u (P.x (i + 1))) + η
  obtain ⟨U,V,h,hc,h₁,h₂,ht⟩ := glue_finite (C := C) (w := u ∘ P.x) hb hA
    (P.inside 0 (Nat.zero_le _)).1 (P.inside _ le_rfl).2 P.step
    (fun i hi => cell_recovery hE hG hb hA (fit i hi) he)
  refine ⟨(U,V),h,P.bracket h₀ hL hd hc h₁ h₂,ht.trans_lt ?_⟩
  unfold C
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  change P.bill E G A u + (P.n:ℝ)*η < r
  have hh : η * ((P.n:ℝ)+1) = r - P.bill E G A u := div_mul_cancel₀ _ (by positivity)
  linarith

theorem Grid.bill_limit {α : ℕ → ℝ} (P : Grid L S) (u : ℝ → ℝ)
    (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) (ha : Tendsto α atTop (𝓝 A)) :
    Tendsto (fun n => P.bill E G (α n) u) atTop (𝓝 (P.bill E G A u)) := by
  exact tendsto_finsetSum _ fun i hi => fee_limit (P.step i (Finset.mem_range.mp hi))
    hE hG hA ha tendsto_const_nhds tendsto_const_nhds

theorem local_upper {p : State L} {b α : ℕ → ℝ} {ε r : ℝ}
    (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hb : ∀ n, 0 < b n) (hp : ∀ n, 0 < α n) (ht : Tendsto b atTop (𝓝 0))
    (hv : ∀ᵐ x ∂rod L, p.2 x = 1) (hε : 0 < ε) (hr : 0 < r)
    (hs : ∀ᵐ x ∂rod L, x ∈ S) (hf : variationCost L E G A p.1 S ≠ ∞)
    (hbills : ∀ P : Grid L S, ∀ᶠ n in atTop, P.bill E G (α n) p.1 < r) :
    ∀ᶠ n in atTop, ∃ q : State L, dist q p < ε ∧ phase E G (b n) (α n) q < ENNReal.ofReal r := by
  obtain ⟨δ,hd,hx⟩ := sample_close hE hG hA hs hf hε
  obtain ⟨P,h₀,h₁,h₂⟩ := fine_grid hL hs δ hd
  have hfit : ∀ᶠ n in atTop, ∀ i < P.n, π*b n < P.x (i + 1) - P.x i := by
    have h := ht.const_mul π
    rw [mul_zero] at h
    simp only [← Finset.mem_range]
    exact (Finset.eventually_all _).mpr (fun i hi =>
      h.eventually (gt_mem_nhds (sub_pos.mpr (P.step i (Finset.mem_range.mp hi)))))
  have hi := ((ht.mul_const π).div_const G).mul_const r
  rw [zero_mul,zero_div,zero_mul] at hi
  filter_upwards [hfit,hbills P,hi.eventually (gt_mem_nhds hε)] with n h ht' hn
  obtain ⟨w,hw,hb',he⟩ := P.recover hE hG (hb n) (hp n) p.1 h₀ h₁ h₂ h ht'
  obtain ⟨q,hq⟩ := to_state hL hw
  have hv' : (fun _ : ℝ => (1:ℝ)) =ᵐ[rod L] p.2 := EventuallyEq.symm hv
  refine ⟨q,?_,?_⟩
  · rw [Prod.dist_eq,max_lt_iff,l1_dist hq.2.1 (EventuallyEq.refl _ _),
        l1_dist hq.2.2 hv']
    have hm : Integrable w.1 (rod L) := (memLp_one_iff_integrable.mp
      (Lp.memLp q.1)).congr hq.2.1.symm
    refine ⟨hx w.1 hm hb',?_⟩
    have heq : (∫ t, |w.2 t - (1:ℝ)| ∂rod L) = ∫ t, 1-w.2 t ∂rod L := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hw.range t h).2)]
    change (∫ t, |w.2 t - (1:ℝ)| ∂rod L) < ε
    rw [heq]
    exact (damage_control hL hE hG (hb n) (hp n) hw).trans_lt
      ((mul_le_mul_of_nonneg_left he.le (by have := hb n; positivity)).trans_lt hn)
  · rw [phase_eval hL hq]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr he

end LeanPF.Gamma
