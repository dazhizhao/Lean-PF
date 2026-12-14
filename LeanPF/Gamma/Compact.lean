module

public import LeanPF.Gamma.Functional

/-! Extraction at the liminf in the L¹ quotient. The phase limit is forced. -/

@[expose] public section
namespace LeanPF.Gamma
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

variable {L E G b A : ℝ}

theorem damage_control (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hb : 0 < b) (hA : 0 < A) {w : Pair} (h : Admissible 0 L w.1 w.2) :
    (∫ x, (1-w.2 x) ∂rod L) ≤ b * π / G * raw L E G b A w := by
  have hv := h.acV.continuousOn
  have hc : ContinuousOn (fun x => 1 - w.2 x) (uIcc 0 L) := continuousOn_const.sub hv
  have ht : (∫ x, (1-w.2 x) ∂rod L) = ∫ x in (0:ℝ)..L, 1 - w.2 x := by
    rw [intervalIntegral.integral_of_le hL.le, setIntegral_congr_set Ioc_ae_eq_Icc]
  rw [ht,raw,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hL.le hc.intervalIntegrable
    ((h.integrable hL hb hA E G).const_mul _)
  intro x hx
  have hr := h.range x hx
  have hi : 0 ≤ E / 2 * weight b A (w.2 x) * deriv w.1 x ^ 2 := by
    have hd := denominator hb hA hr
    unfold weight
    positivity
  have hh : 1 - w.2 x ≤ b * π / G * (G / π * ((1-w.2 x^2)/b+b*deriv w.2 x^2)) := by
    rw [← mul_assoc, show b * π / G * (G / π) = b by field_simp,
      mul_add, mul_div_cancel₀ _ hb.ne']
    nlinarith [hr.1,hr.2,sq_nonneg (b*deriv w.2 x)]
  exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hi) (by positivity))

theorem intact_of_limit {b A : ℕ → ℝ} {p : State L} {w : ℕ → Pair} {r : ℝ}
    (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hb : ∀ n, 0 < b n)
    (hA : ∀ n, 0 < A n) (ht : Tendsto b atTop (𝓝 0))
    (hw : ∀ n, Admissible 0 L (w n).1 (w n).2)
    (hc : ∀ᵐ x ∂rod L, Tendsto (fun n => (w n).2 x) atTop (𝓝 (p.2 x)))
    (hr : Tendsto (fun n => raw L E G (b n) (A n) (w n)) atTop (𝓝 r)) :
    ∀ᵐ x ∂rod L, p.2 x = 1 := by
  have hm : ∀ᵐ x ∂rod L, x ∈ Icc 0 L := ae_restrict_mem measurableSet_Icc
  have hi (n : ℕ) : Integrable (fun x => 1 - (w n).2 x) (rod L) := by
    have h : ContinuousOn (w n).2 (Icc 0 L) := by
      simpa only [uIcc_of_le hL.le] using (hw n).acV.continuousOn
    exact (continuousOn_const.sub h).integrableOn_Icc
  have hlim : ∀ᵐ x ∂rod L, Tendsto (fun n => 1 - (w n).2 x) atTop (𝓝 (1-p.2 x)) := by
    filter_upwards [hc] with x hx using hx.const_sub 1
  have hd := tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (hi n).aestronglyMeasurable) (integrable_const _) (by
      intro n
      filter_upwards [hm] with x hx
      have hg := (hw n).range x hx
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [hg.1,hg.2]) hlim
  have hu := ((ht.mul_const π).div_const G).mul hr
  rw [zero_mul,zero_div,zero_mul] at hu
  have h0 : 0 ≤ᵐ[rod L] fun x => 1-p.2 x := by
    filter_upwards [hm,hc] with x hx h
    exact sub_nonneg.mpr (le_of_tendsto h (.of_forall fun n => ((hw n).range x hx).2))
  have h1 := le_of_tendsto_of_tendsto' hd hu
    (fun n => damage_control hL hE hG (hb n) (hA n) (hw n))
  have hf : Integrable (fun x => 1-p.2 x) (rod L) :=
    (integrable_const (1:ℝ)).sub (memLp_one_iff_integrable.mp (Lp.memLp p.2))
  have hh := (integral_eq_zero_iff_of_nonneg_ae h0 hf).mp
    (le_antisymm h1 (integral_nonneg_of_ae h0))
  filter_upwards [hh] with x hx
  exact (sub_eq_zero.mp hx).symm

/-- Cofinal extraction suffices. No uniform coercivity or convergence of minimizers is used. -/
theorem liminf_fields {b A : ℕ → ℝ} {p : State L} {P : ℕ → State L}
    (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hb : ∀ n, 0 < b n)
    (hA : ∀ n, 0 < A n) (ht : Tendsto b atTop (𝓝 0)) (hp : Tendsto P atTop (𝓝 p))
    (hf : liminf (fun n => phase E G (b n) (A n) (P n)) atTop ≠ ∞) :
    (∀ᵐ x ∂rod L, p.2 x = 1) ∧
    ∃ (ψ : ℕ → ℕ) (w : ℕ → Pair), Tendsto ψ atTop atTop ∧
      (∀ n, Represents (P (ψ n)) (w n)) ∧
      (∀ᵐ x ∂rod L, Tendsto (fun n => (w n).1 x) atTop (𝓝 (p.1 x)) ∧
        Tendsto (fun n => (w n).2 x) atTop (𝓝 1)) ∧
      Tendsto (fun n => raw L E G (b (ψ n)) (A (ψ n)) (w n)) atTop
        (𝓝 (liminf (fun n => phase E G (b n) (A n) (P n)) atTop).toReal) := by
  let e := fun n => phase E G (b n) (A n) (P n)
  obtain ⟨j,hj,hj'⟩ := exists_seq_tendsto_liminf (u := e) (f := atTop)
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 (hj.eventually (isOpen_ne.mem_nhds hf))
  let i := fun n => j (n+n₀)
  have hi := hj'.comp (tendsto_add_atTop_nat n₀)
  obtain ⟨l,hl,hl'⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((continuous_fst.tendsto p).comp hp).comp hi)).exists_seq_tendsto_ae
  obtain ⟨m,hm,hm'⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((continuous_snd.tendsto p).comp hp).comp (hi.comp hl.tendsto_atTop))).exists_seq_tendsto_ae
  let ψ := fun n => i (l (m n))
  have hψ : Tendsto ψ atTop atTop :=
    hi.comp (hl.tendsto_atTop.comp hm.tendsto_atTop)
  have hψe : Tendsto (e ∘ ψ) atTop (𝓝 (liminf e atTop)) :=
    hj.comp ((tendsto_add_atTop_nat n₀).comp (hl.tendsto_atTop.comp hm.tendsto_atTop))
  have hh (n : ℕ) : e (ψ n) ≠ ∞ := hn (l (m n)+n₀) (Nat.le_add_left _ _)
  choose w hw he using fun n => get_rep hL hE hG (hb (ψ n)) (hA (ψ n)) (hh n)
  have hw' : ∀ᵐ x ∂rod L, ∀ n, (w n).1 x = (P (ψ n)).1 x ∧
      (w n).2 x = (P (ψ n)).2 x :=
    ae_all_iff.mpr fun n => (hw n).2.1.and (hw n).2.2
  have hu : ∀ᵐ x ∂rod L, Tendsto (fun n => (w n).1 x) atTop (𝓝 (p.1 x)) := by
    filter_upwards [hw',hl'] with x hx ha
    exact (ha.comp hm.tendsto_atTop).congr fun n => (hx n).1.symm
  have hv : ∀ᵐ x ∂rod L, Tendsto (fun n => (w n).2 x) atTop (𝓝 (p.2 x)) := by
    filter_upwards [hw',hm'] with x hx ha
    exact ha.congr fun n => (hx n).2.symm
  have hraw := ((ENNReal.tendsto_toReal hf).comp hψe).congr (fun n => (he n).symm)
  have hk := intact_of_limit (p := p) hL hE hG (fun n => hb (ψ n)) (fun n => hA (ψ n))
    (ht.comp hψ) (fun n => (hw n).1) hv hraw
  refine ⟨hk,ψ,w,hψ,hw,?_,hraw⟩
  filter_upwards [hu,hv,hk] with x hx hy hf'
  exact ⟨hx,hf' ▸ hy⟩

end LeanPF.Gamma
