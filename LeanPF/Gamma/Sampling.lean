module

public import LeanPF.Gamma.Regulated
public import LeanPF.Gamma.Mesh

/-! Uniform L¹ approximation by any bounded-between-endpoints interpolation.
Only the samples on the selected conull set need to have a finite budget. -/

@[expose] public section
namespace LeanPF.Gamma
open Real MeasureTheory Set Filter
open scoped Topology ENNReal

variable {L E G A : ℝ} {S : Set ℝ}

/-- A pointwise bracket, with both samples less than δ away. -/
def Bracket (L : ℝ) (S : Set ℝ) (f u : ℝ → ℝ) (δ : ℝ) :=
  ∀ t ∈ Icc 0 L, ∃ a ∈ S ∩ Ioo 0 L, ∃ d ∈ S ∩ Ioo 0 L,
      |a - t| < δ ∧ |d - t| < δ ∧ u t ∈ uIcc (f a) (f d)

theorem l1_dist {p q : Field L} {u v : ℝ → ℝ}
    (hp : u =ᵐ[rod L] p) (hq : v =ᵐ[rod L] q) :
    dist p q = ∫ t, |u t - v t| ∂rod L := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [hp,hq,Lp.coeFn_sub p q] with t ht ht' hd
  simp only [hd, Pi.sub_apply,ht,ht',Real.norm_eq_abs]

theorem to_state (hL : 0 < L) {w : Pair} (hw : Admissible 0 L w.1 w.2) :
    ∃ p : State L, Represents p w := by
  have u : ContinuousOn w.1 (Icc 0 L) := by
    simpa only [uIcc_of_le hL.le] using hw.acU.continuousOn
  have v : ContinuousOn w.2 (Icc 0 L) := by
    simpa only [uIcc_of_le hL.le] using hw.acV.continuousOn
  have hu : Integrable w.1 (rod L) := u.integrableOn_Icc
  have hv : Integrable w.2 (rod L) := v.integrableOn_Icc
  exact ⟨(hu.toL1 w.1,hv.toL1 w.2),hw,hu.coeFn_toL1.symm,hv.coeFn_toL1.symm⟩

theorem sample_close {p : Field L} (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hs : ∀ᵐ t ∂rod L, t ∈ S) (hf : variationCost L E G A p S ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ → ℝ, Integrable u (rod L) →
      Bracket L S p u δ → (∫ t, |u t - p t| ∂rod L) < ε := by
  obtain ⟨M,hM,hb⟩ := bounded_samples hE hG hA hf
  by_contra! h
  let δ := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu hc he using fun n : ℕ => h (δ n) (by unfold δ; positivity)
  have hn (x : ℝ) : ∀ᵐ t ∂rod L, t ≠ x := by
    rw [ae_iff]
    simp
  have hi : ∀ᵐ t ∂rod L, t ∈ S ∩ Ioo 0 L := by
    filter_upwards [hs, ae_restrict_mem (μ := volume) (s := Icc (0:ℝ) L) measurableSet_Icc,
      (hn 0), (hn L)] with t ht h1 h2 h3
    exact ⟨ht,lt_of_le_of_ne h1.1 h2.symm,lt_of_le_of_ne h1.2 h3⟩
  have hk : ∀ᵐ t ∂rod L, t ∈ S ∩ Ioo 0 L → ContinuousWithinAt p (S ∩ Ioo 0 L) t := by
    rw [ae_iff]
    simp only [not_imp]
    exact (regular_points hE hG hA hf).measure_zero _
  have hlim : ∀ᵐ t ∂rod L, Tendsto (fun n => |u n t - p t|) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hi,hk] with t ht ht'
    have hx : Tendsto (fun n => u n t) atTop (𝓝 (p t)) := by
      apply Metric.tendsto_nhds.mpr
      intro r hr
      obtain ⟨s,hs',hsx⟩ := Metric.continuousWithinAt_iff.mp (ht' ht) r hr
      filter_upwards [hd.eventually (gt_mem_nhds hs')] with n hn
      obtain ⟨a,ha,d,hd',ha',hd'',hu'⟩ := hc n t (Ioo_subset_Icc_self ht.2)
      have h1 := hsx ha (by rw [Real.dist_eq]; exact ha'.trans hn)
      have h2 := hsx hd' (by rw [Real.dist_eq]; exact hd''.trans hn)
      rw [Real.dist_eq,abs_lt] at h1 h2 ⊢
      rcases mem_uIcc.mp hu' with h|h <;> constructor <;> linarith
    simpa only [sub_self,abs_zero] using (hx.sub_const (p t)).abs
  have hmeas (n) : AEStronglyMeasurable (fun t => |u n t - p t|) (rod L) :=
    ((hu n).aestronglyMeasurable.sub (Lp.aestronglyMeasurable p)).norm
  have hbound (n) : ∀ᵐ t ∂rod L, ‖|u n t - p t|‖ ≤ 2*M := by
    filter_upwards [hi] with t ht
    obtain ⟨a,ha,d,hd',_,_,hr⟩ := hc n t (Ioo_subset_Icc_self ht.2)
    have h1 := abs_le.mp (hb a ha)
    have h2 := abs_le.mp (hb d hd')
    have h3 := abs_le.mp (hb t ht)
    rw [Real.norm_eq_abs,abs_abs,abs_le]
    rcases mem_uIcc.mp hr with h|h <;> constructor <;> linarith
  have hi' := tendsto_integral_of_dominated_convergence (fun _ => 2*M) hmeas
    (integrable_const _) hbound hlim
  rw [integral_zero] at hi'
  exact hε.not_ge (ge_of_tendsto' hi' he)

end LeanPF.Gamma
