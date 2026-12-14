module

public import LeanPF.PlaneStress.Constitutive
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A finite-speed comparison on a contracting interval. Both backward
directions are feasible even at the two moving faces. Only the time partial
needs joint continuity. We never differentiate on the initial face. -/

@[expose] public section
namespace LeanPF.PlaneStress
open Set Filter
open scoped Topology

variable {a b s K : ℝ} {V X F : Field2}

private def wedge (a b s K : ℝ) : Set (ℝ × ℝ) :=
  (Icc a b ×ˢ Icc 0 s) ∩ {p | a + K*p.2 ≤ p.1 ∧ p.1 ≤ b - K*p.2}

private theorem retreat {x t v d : ℝ} (hk : 0 < K) (h : (x, t) ∈ wedge a b s K)
    (hv : |v| ≤ K) (hd : 0 < d) (ht : d < t) :
    (x + v*d, t-d) ∈ wedge a b s K := by
  have lp : a + K * t ≤ x := h.2.1
  have rp : x ≤ b - K * t := h.2.2
  obtain ⟨hl,hr⟩ := abs_le.mp hv
  have e : a + K*(t-d) ≤ x + v*d := by linarith [mul_le_mul_of_nonneg_right hl hd.le]
  have f : x + v*d ≤ b - K*(t-d) := by linarith [mul_le_mul_of_nonneg_right hr hd.le]
  have h0 := mul_pos hk (sub_pos.mpr ht)
  have ts : t ≤ s := h.1.2.2
  exact ⟨⟨⟨by linarith,by linarith⟩,sub_nonneg.mpr ht.le,by linarith⟩,e,f⟩

private theorem max_initial
    (hk : 0 < K)
    (hf : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc 0 s))
    (hx : ∀ x ∈ Icc a b, ∀ t ∈ Ioc 0 s, HasDerivAt (fun u => V u t) (X x t) x)
    (ht : ∀ x ∈ Icc a b, ∀ t ∈ Ioc 0 s, HasDerivAt (V x) (F x t) t)
    (hineq : ∀ x ∈ Icc a b, ∀ t ∈ Ioc 0 s, F x t ≤ K * |X x t|)
    {ε x t : ℝ} (he : 0 < ε) (h : (x, t) ∈ wedge a b s K)
    (hm : IsMaxOn (fun p : ℝ × ℝ => V p.1 p.2 - ε*p.2) (wedge a b s K) (x, t)) :
    t = 0 := by
  have hxt : x ∈ Icc a b := h.1.1
  have hts : t ∈ Icc 0 s := h.1.2
  by_contra hne
  have ht0 := hts.1.lt_of_ne (Ne.symm hne)
  have hto : t ∈ Ioc 0 s := ⟨ht0,hts.2⟩
  have hb := hineq x hxt t hto
  obtain ⟨v,hv,heq⟩ : ∃ v : ℝ, |v| ≤ K ∧ X x t * v = K * |X x t| := by
    rcases le_total 0 (X x t) with hp|hn
    · exact ⟨K,(abs_of_pos hk).le,by rw [abs_of_nonneg hp,mul_comm]⟩
    exact ⟨-K,by rw [abs_neg,abs_of_pos hk],by rw [abs_of_nonpos hn]; ring⟩
  have der : HasDerivAt (fun d : ℝ => V (x+v*d) t) (K*|X x t|) 0 := by
    have hy : HasDerivAt (fun u => V u t) (X x t) (x+v*0) := by
      rw [mul_zero,add_zero]
      exact hx x hxt t hto
    rw [← heq]
    exact hy.comp 0 ((hasDerivAt_const_mul v).const_add x)
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp (hf (x, t) h.1) (ε/2) (half_pos he)
  have small : ∀ᶠ d : ℝ in 𝓝[>] 0, d < t ∧ d < δ ∧ K*d < δ := by
    have he' := (show Continuous (fun d : ℝ => K*d) by fun_prop).continuousAt
      (x := 0) |>.tendsto
    have hkd := he'.eventually (eventually_lt_nhds (show K*0 < δ by simpa))
    exact ((eventually_lt_nhds ht0).and ((eventually_lt_nhds hδ).and hkd)).filter_mono
      nhdsWithin_le_nhds
  have slope := der.tendsto_slope_zero_right.eventually_const_lt
    (show K*|X x t| - ε/2 < K*|X x t| by linarith)
  have hd0 : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,⟨hdt,hds,hkd⟩,hlo⟩ := (hd0.and (small.and slope)).exists
  change 0 < d at hd
  simp only [smul_eq_mul,zero_add,mul_zero,add_zero] at hlo
  have hstep := (lt_div_iff₀ hd).mp (show K*|X x t| - ε/2 <
    (V (x+v*d) t - V x t)/d by simpa only [div_eq_inv_mul] using hlo)
  have hret := retreat hk h hv hd hdt
  have hnew : x+v*d ∈ Icc a b := hret.1.1
  have hj (u : ℝ) (hu : u ∈ Icc (t-d) t) := ht _ hnew u
    ⟨lt_of_lt_of_le (sub_pos.mpr hdt) hu.1,hu.2.trans hts.2⟩
  obtain ⟨u,hu,hmv⟩ := exists_hasDerivAt_eq_slope (V (x+v*d)) (F (x+v*d))
    (sub_lt_self t hd) (fun u hu => (hj u hu).continuousAt.continuousWithinAt)
    (fun u hu => hj u (Ioo_subset_Icc_self hu))
  have hdist : dist (x+v*d,u) (x, t) < δ := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    simp only [add_sub_cancel_left,abs_mul,abs_of_pos hd]
    exact ⟨(mul_le_mul_of_nonneg_right hv hd.le).trans_lt hkd,
      abs_lt.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩⟩
  have hfar := hnear (x := (x+v*d,u))
    ⟨hnew,⟨by linarith [hu.1],hu.2.le.trans hts.2⟩⟩ hdist
  change dist (F (x+v*d) u) (F x t) < ε/2 at hfar
  rw [Real.dist_eq] at hfar
  have hup := (abs_lt.mp hfar).2
  rw [show t-(t-d) = d by ring] at hmv
  have hfall := (div_lt_iff₀ hd).mp (show
      (V (x+v*d) t - V (x+v*d) (t-d))/d < K*|X x t| + ε/2 by rw [← hmv]; linarith)
  have hmax : V (x+v*d) (t-d) - ε*(t-d) ≤ V x t - ε*t := hm hret
  linarith only [hmax,hstep,hfall]

/-- A contracting-interval maximum principle for slice derivatives. The
estimate holds all the way to the moving edges and to the last time slice. -/
theorem shrinking_maximum
    (hk : 0 < K)
    (hc : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ Icc 0 s))
    (hf : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc 0 s))
    (h0 : ∀ x ∈ Icc a b, V x 0 = 0)
    (hx : ∀ x ∈ Icc a b, ∀ t ∈ Ioc 0 s, HasDerivAt (fun u => V u t) (X x t) x)
    (ht : ∀ x ∈ Icc a b, ∀ t ∈ Ioc 0 s, HasDerivAt (V x) (F x t) t)
    (hineq : ∀ x ∈ Icc a b, ∀ t ∈ Ioc 0 s, F x t ≤ K * |X x t|)
    {x t : ℝ} (h : t ∈ Icc 0 s) (hl : a + K * t ≤ x) (hr : x ≤ b - K * t) :
    V x t ≤ 0 := by
  have hp := mul_nonneg hk.le h.1
  have hi : (x, t) ∈ wedge a b s K := ⟨⟨⟨by linarith,by linarith⟩,h⟩,hl,hr⟩
  have compact : IsCompact (wedge a b s K) := by
    apply (isCompact_Icc.prod isCompact_Icc).inter_right
    have left : IsClosed {p : ℝ × ℝ | a + K*p.2 ≤ p.1} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have right : IsClosed {p : ℝ × ℝ | p.1 ≤ b - K*p.2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact left.inter right
  by_contra! hv
  have htp : 0 < t := h.1.lt_of_ne (by
    rintro rfl
    exact hv.ne (h0 x hi.1.1).symm)
  let ε := V x t / (2*t)
  have he : 0 < ε := by unfold ε; positivity
  have hm : ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2 - ε*p.2) (wedge a b s K) :=
    (hc.mono inter_subset_left).sub (continuous_const.mul continuous_snd).continuousOn
  obtain ⟨⟨u,r⟩,hur,hmax⟩ := compact.exists_isMaxOn ⟨_,hi⟩ hm
  have er : r = 0 := max_initial hk hf hx ht hineq he hur hmax
  have hi' : V x t - ε*t ≤ V u r - ε*r := hmax hi
  rw [er,h0 u hur.1.1, mul_zero,sub_zero] at hi'
  have ee : ε*t = V x t / 2 := by unfold ε; field_simp
  linarith

end LeanPF.PlaneStress
