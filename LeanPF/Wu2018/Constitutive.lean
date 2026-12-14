module

public import LeanPF.Wu2018.Model
public import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Physical endpoints and the scope of separate convexity in W18 (2.39) -/

@[expose] public section
namespace LeanPF.Wu
open Real Filter Set
open scoped Topology

private theorem denom {A d : ℝ} (ha : 0 < A) (hd : d ∈ Icc (0 : ℝ) 1) :
    0 < (1-d)^2 + A * α d := by
  rcases hd.2.eq_or_lt with e|e
  · simp [e, alpha_one, ha]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr e))
    (mul_nonneg ha.le (alpha_mem_Icc hd).1)

theorem omega_deriv {A d : ℝ} (ha : 0 < A) (hd : d ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (omega A) (-2*A*(1-d)/((1-d)^2 + A*α d)^2) d := by
  have h := ((hasDerivAt_id' d).const_sub 1).pow 2
  apply (h.fun_div (h.add ((alpha_hasDerivAt d).const_mul A)) (denom ha hd).ne').congr_deriv
  norm_num [α]
  ring

theorem omega_strict {A : ℝ} (ha : 0 < A) : StrictAntiOn (omega A) (Icc 0 1) := by
  intro d hd e he hde
  have hs := Icc_subset_Icc hd.1 he.2
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope (omega A)
    (fun x => -2*A*(1-x)/((1-x)^2 + A*α x)^2) hde
    (fun x hx => (omega_deriv ha (hs hx)).continuousAt.continuousWithinAt)
    (fun x hx => omega_deriv ha (hs (Ioo_subset_Icc_self hx)))
  have neg : (omega A e - omega A d)/(e-d) < 0 := by
    rw [← eq]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) ha) (sub_pos.mpr (hc.2.trans_le he.2)))
      (sq_pos_of_pos (denom ha (hs (Ioo_subset_Icc_self hc))))
  have : omega A e - omega A d < 0 := by
    simpa using (div_lt_iff₀ (sub_pos.mpr hde)).mp neg
  exact sub_neg.mp this

theorem omega_limit {A : ℝ} (ha : 0 < A) :
    Tendsto (omega A) (𝓝[<] 1) (𝓝 0) := by
  have ht := (omega_deriv ha (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩))
  rw [← (omega_endpoints ha).2]
  exact ht.continuousAt.continuousWithinAt.tendsto

theorem phi_limit {A : ℝ} (ha : 0 < A) : Tendsto (phi A) (𝓝[<] 1) atTop := by
  have hg : Tendsto (fun d : ℝ => (1-d)^2) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show Continuous (fun d : ℝ => (1-d)^2) by fun_prop).continuousWithinAt
        (s := Iio 1) (x := 1) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact sq_pos_of_pos (sub_pos.mpr hd)
  have ht : Tendsto (fun d => A*α d) (𝓝[<] 1) (𝓝 A) := by
    simpa [alpha_one] using ((alpha_hasDerivAt 1).const_mul A).continuousAt.continuousWithinAt
      (s := Iio 1) |>.tendsto
  simpa only [phi, div_eq_mul_inv] using! ht.pos_mul_atTop ha hg.inv_tendsto_nhdsGT_zero

/-- Even for A=1, scalar stored energy need not be jointly convex in strain and damage.
This does not contradict fixed-strain convexity. -/
theorem joint_midpoint_violation :
    let ψ := fun ε d : ℝ => omega 1 d * ε^2 / 2
    (ψ 1 (1 / 4) + ψ 3 (3 / 4))/2 < ψ 2 (1 / 2) := by
  norm_num [omega, α]

/-- Center and edge agree at zero damage. This condition alone fixes no stress. -/
theorem zero_field_edge_identity (k : ℝ) : α 0 * (1-k/(1-0)^2) = 0 := by
  rw [alpha_zero,zero_mul]

/-- Left-limit growth of the compliance derivative relative to the square
of the degradation function as damage approaches one. -/
theorem printed_order_fails {A : ℝ} (ha : 0 < A) :
    ¬ Asymptotics.IsBigO (𝓝[<] 1) (deriv (phi A)) (fun d => omega A d ^ 2) := by
  intro h
  have hzero := h.trans_tendsto (by simpa using (omega_limit ha).pow 2)
  have small := hzero.eventually (gt_mem_nhds (show (0 : ℝ) < 2*A by positivity))
  have hint : ∀ᶠ d : ℝ in 𝓝[<] 1, d ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨d,hd,lt⟩ := (hint.and small).exists
  rw [(phi_hasDerivAt A hd.2).deriv] at lt
  have hu := sub_pos.mpr hd.2
  have hw : (1-d)^3 ≤ 1 := pow_le_one₀ hu.le (by linarith [hd.1])
  exact (not_lt.mpr (le_div_iff₀ (pow_pos hu 3) |>.mpr
    (mul_le_of_le_one_right (by positivity) hw))) lt

/-- The product of the squared degradation and compliance derivative tends to zero. -/
theorem corrected_order {A : ℝ} (ha : 0 < A) :
    Tendsto (fun d => omega A d ^ 2 * deriv (phi A) d) (𝓝[<] 1) (𝓝 0) := by
  let r (d : ℝ) := 2*A*(1-d)/((1-d)^2+A*α d)^2
  have hr : ContinuousAt r 1 := by
    unfold r α
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num [ha.ne'])
  have ht : Tendsto r (𝓝[<] 1) (𝓝 0) := by
    simpa [r] using hr.continuousWithinAt (s := Iio 1) |>.tendsto
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with d hd
  have hn := denom ha ⟨hd.1.le,hd.2.le⟩
  have hp := sub_pos.mpr hd.2
  rw [(phi_hasDerivAt A hd.2).deriv]
  unfold omega r
  field_simp

/-- A finite-endpoint obstruction. A differentiable unbounded auxiliary compliance
cannot have derivative of order O(ω²) when ω tends to zero. -/
theorem growth_obstruction {μ ω : ℝ → ℝ} (hμ : Tendsto μ (𝓝[<] 1) atTop)
    (hω : Tendsto ω (𝓝[<] 1) (𝓝 0))
    (hd : ∀ᶠ d in 𝓝[<] (1 : ℝ), DifferentiableAt ℝ μ d) :
    ¬ Asymptotics.IsBigO (𝓝[<] 1) (deriv μ) (fun d => ω d ^ 2) := by
  intro h
  have hz := h.trans_tendsto (by simpa using hω.pow 2)
  have ht := hd.and (hz.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨a,ha,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  obtain ⟨x,hax,hx⟩ := exists_between ha
  obtain ⟨y,hy,hy'⟩ := (hμ.eventually (eventually_gt_atTop (μ x + (1-x))) |>.and
    (show ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo x 1 from Ioo_mem_nhdsLT hx)).exists
  have sub : Icc x y ⊆ Ioo a 1 := fun _ hr => ⟨hax.trans_le hr.1,hr.2.trans_lt hy'.2⟩
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope μ (deriv μ) hy'.1
    (fun _ hr => (hs (sub hr)).1.continuousAt.continuousWithinAt)
    (fun _ hr => (hs (sub (Ioo_subset_Icc_self hr))).1.hasDerivAt)
  have le : deriv μ c < 1 := (hs (sub (Ioo_subset_Icc_self hc))).2
  rw [eq,div_lt_iff₀ (sub_pos.mpr hy'.1)] at le
  linarith [hy'.2]

end LeanPF.Wu
