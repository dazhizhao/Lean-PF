module

public import LeanPF.Wu2018.Endpoint

/-! # Sensitivities of opening near the traction-free endpoint
A vertical strip between two opening levels forces a large positive slope even
at a point with small error in the opening. The derivative is with respect to
residual integrity z, holding the mesh fixed.
-/

public section
namespace LeanPF.Wu
open Real Filter Set
open scoped Topology

/-- Differentiability at positive residual integrity; no endpoint derivative is assumed. -/
theorem sampled_differentiable (N : ℕ) {z : ℝ} (hz : 0 < z) :
    DifferentiableAt ℝ (sampled N) z := by
  have hi : ∀ t : ℝ, DifferentiableAt ℝ (fun x => invY x t) z := by
    intro t
    have h := opening_denom_pos z t hz
    have hd : DifferentiableAt ℝ (fun x => 1 - (1-x^2)*cos t^2) z := by fun_prop
    exact (show DifferentiableAt ℝ (fun _ : ℝ => (1:ℝ)) z by fun_prop).div
      (hd.sqrt h.ne') (Real.sqrt_pos.mpr h).ne'
  apply DifferentiableAt.div_const
  apply DifferentiableAt.fun_sum
  intro i _
  exact (show DifferentiableAt ℝ (fun s : ℝ => s) z by fun_prop).mul
    (((hi (node N i)).mul (hi (node N (i+1)))).sub_const 1)

/-- Between the last low value and the first subsequent high value all
intermediate samples are inside the target window. -/
private theorem steep_crossing {f : ℝ → ℝ} {a b lo hi M : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x) (ha : f a ≤ lo)
    (hb : hi ≤ f b) (hl : lo < hi) (hm : 0 < M) (hgap : M * (b - a) < hi - lo) :
    ∃ z ∈ Ioo a b, f z ∈ Ioo lo hi ∧ M < deriv f z := by
  have hc : ContinuousOn f (Icc a b) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have left : IsCompact {x ∈ Icc a b | f x ≤ lo} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le hc continuousOn_const) (fun _ h => h.1)
  obtain ⟨x,⟨hx,hfx⟩,hxmax⟩ := left.exists_isMaxOn
    ⟨a,left_mem_Icc.mpr hab.le,ha⟩ continuousOn_id
  have sub : Icc x b ⊆ Icc a b := Icc_subset_Icc hx.1 le_rfl
  have right : IsCompact {t ∈ Icc x b | hi ≤ f t} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le continuousOn_const (hc.mono sub)) (fun _ h => h.1)
  obtain ⟨y,⟨hy,hfy⟩,hymin⟩ := right.exists_isMinOn
    ⟨b,right_mem_Icc.mpr hx.2,hb⟩ continuousOn_id
  have hxy : x < y := lt_of_le_of_ne hy.1 (by
    intro he
    rw [he] at hfx
    exact hl.not_ge (hfy.trans hfx))
  have sub' : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hxy (hc.mono sub')
    (fun _ h => (hd _ (sub' (Ioo_subset_Icc_self h))).hasDerivAt)
  have hxz : z ∈ Ioo a b := ⟨hx.1.trans_lt hz.1,hz.2.trans_le hy.2⟩
  refine ⟨z,hxz,⟨?_,?_⟩,?_⟩
  · exact lt_of_not_ge (fun h => hz.1.not_ge
      (isMaxOn_iff.mp hxmax z ⟨Ioo_subset_Icc_self hxz,h⟩))
  · exact lt_of_not_ge (fun h => hz.2.not_ge
      (isMinOn_iff.mp hymin z ⟨⟨hz.1.le,hxz.2.le⟩,h⟩))
  · rw [eq,lt_div_iff₀ (sub_pos.mpr hxy)]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub hy.2 hx.1) hm.le).trans_lt
      (hgap.trans_le (sub_le_sub hfy hfx))

/-- The interpolated opening can have arbitrarily accurate values and arbitrarily
large positive slopes at the same point, whereas the continuum slope is -1. -/
theorem sensitivity_spike {ε M : ℝ} (he : 0 < ε) (hm : 0 < M) :
    ∀ᶠ N : ℕ in atTop, ∃ z ∈ Ioo (0 : ℝ) (min ε 1),
      |sampled N z - (1-z)| < ε ∧ M < deriv (sampled N) z := by
  obtain ⟨δ,hδ,hd⟩ := exists_between
    (lt_min he (sub_pos.mpr noncommuting.2.2))
  have d1 := (lt_min_iff.mp hd).1
  have d2 := (lt_min_iff.mp hd).2
  obtain ⟨b,hb,hb'⟩ := exists_between
    (lt_min (lt_min he one_pos) (show 0 < δ/(2*(M+1)) by positivity))
  have h1 := (lt_min_iff.mp hb').1
  have h2 := (lt_div_iff₀ (by positivity : 0 < 2*(M+1))).mp (lt_min_iff.mp hb').2
  have h3 : b*M + b < δ/2 := by linarith
  have h4 : 1-δ/2 < 1-b := by linarith [mul_pos hb hm]
  have h5 : 2/π < 1-δ := by linarith
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    endpoint_refinement.eventually (gt_mem_nhds h5),
    (sampled_tendsto b hb (lt_min_iff.mp h1).2).eventually (lt_mem_nhds h4)]
    with N hn hl hr
  obtain ⟨a,ha,hfa⟩ := (show (∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo 0 b) from
    Ioo_mem_nhdsGT hb).and ((sampled_endpoint hn).eventually (gt_mem_nhds hl)) |>.exists
  have reg : ∀ x ∈ Icc a b, DifferentiableAt ℝ (sampled N) x :=
    fun _ h => sampled_differentiable N (ha.1.trans_le h.1)
  obtain ⟨z,hz,hf,hs⟩ := steep_crossing ha.2 reg hfa.le hr.le
    (by linarith) hm (by linarith [mul_pos hm ha.1])
  refine ⟨z,⟨ha.1.trans hz.1,hz.2.trans h1⟩,abs_lt.mpr ⟨?_,?_⟩,hs⟩
  · linarith [hf.1,ha.1,hz.1]
  · linarith [hf.2,hz.2,(lt_min_iff.mp h1).1]

end LeanPF.Wu
