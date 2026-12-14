module

public import LeanPF.Wu2018.Sensitivity

/-!
# Two branches of the prescribed-profile P1 reconstruction

The field is sampled at the exact continuum stress ratio z. These roots concern
the reconstructed displacement, without imposing any finite element equilibrium.
-/

@[expose] public section

namespace LeanPF.Wu

open Real Filter Set
open scoped Topology

/-- Dimensionless displacement with the peak stress held fixed. -/
noncomputable def sampledLoad (N : ℕ) (l g z : ℝ) := l * z + g * sampled N z

/-- Unique continuum solution at g=1 for l<U<1. -/
noncomputable def continuumRoot (l U : ℝ) := (1 - U) / (1 - l)

theorem continuumRoot_spec {l U : ℝ} (hl : l < U) (hu : U < 1) :
    continuumRoot l U ∈ Ioo (0 : ℝ) 1 ∧
    ∀ z : ℝ, l * z + (1 - z) = U ↔ z = continuumRoot l U := by
  have h := sub_pos.mpr (hl.trans hu)
  unfold continuumRoot
  refine ⟨⟨div_pos (sub_pos.mpr hu) h, (div_lt_one h).mpr (by linarith)⟩, ?_⟩
  intro z
  rw [eq_div_iff h.ne']
  constructor <;> intro he <;> linarith

theorem sampledLoad_differentiable (N : ℕ) (l g : ℝ) {z : ℝ} (hz : 0 < z) :
    DifferentiableAt ℝ (sampledLoad N l g) z :=
  (differentiableAt_id.const_mul l).add ((sampled_differentiable N hz).const_mul g)

theorem sampledLoad_one (N : ℕ) (l g : ℝ) : sampledLoad N l g 1 = l := by
  simp [sampledLoad, sampled, cell, invY]

/-- The right-hand limit, not the totalized value of the formula at zero. -/
theorem sampledLoad_endpoint (l : ℝ) {N : ℕ} (hn : 0 < N) :
    Tendsto (sampledLoad N l 1) (𝓝[>] 0) (𝓝 (1 / (N * sin (mesh N)))) := by
  have hz : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  unfold sampledLoad
  simpa only [one_mul, mul_zero, zero_add] using
    (hz.const_mul l).add (sampled_endpoint hn)

/-- A low-high-low bracket for the actual finite sum at every sufficiently fine mesh. -/
theorem branch_bracket {l U : ℝ} (hl : l < U) (hu : U < 1) (he : 2 / π < U) :
    ∀ᶠ N : ℕ in atTop, ∃ a ∈ Ioo (0 : ℝ) (continuumRoot l U / 2),
      sampledLoad N l 1 a < U ∧ U < sampledLoad N l 1 (continuumRoot l U / 2) ∧
      sampledLoad N l 1 1 < U := by
  let s := continuumRoot l U / 2
  have h := (continuumRoot_spec hl hu).1
  have hs : 0 < s := half_pos h.1
  have hs1 : s < 1 := (half_lt_self h.1).trans h.2
  have hmid : U < l * s + (1 - s) := by
    have hc := ((continuumRoot_spec hl hu).2 _).mpr rfl
    unfold s
    linarith
  have hlim : Tendsto (fun N => sampledLoad N l 1 s) atTop (𝓝 (l * s + (1 - s))) := by
    simpa only [sampledLoad, one_mul] using
      (sampled_tendsto s hs hs1).const_add (l * s)
  filter_upwards [eventually_gt_atTop (0 : ℕ), endpoint_refinement.eventually (gt_mem_nhds he),
    hlim.eventually (lt_mem_nhds hmid)] with N hn hleft hright
  obtain ⟨a, ha, hfa⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo (0 : ℝ) s from
    Ioo_mem_nhdsGT hs).and ((sampledLoad_endpoint l hn).eventually (gt_mem_nhds hleft))).exists
  exact ⟨a, ha, hfa, hright, (sampledLoad_one N l 1).trans_lt hl⟩

/-- There is a root on either side of half the unique continuum solution. -/
theorem two_roots {l U : ℝ} (hl : l < U) (hu : U < 1) (he : 2 / π < U) :
    ∀ᶠ N : ℕ in atTop, ∃ x y : ℝ,
      x ∈ Ioo 0 (continuumRoot l U / 2) ∧ y ∈ Ioo (continuumRoot l U / 2) 1 ∧
      sampledLoad N l 1 x = U ∧ sampledLoad N l 1 y = U := by
  have h := (continuumRoot_spec hl hu).1
  have hs := half_pos h.1
  have hs1 := (half_lt_self h.1).trans h.2
  filter_upwards [branch_bracket hl hu he] with N hb
  obtain ⟨a, ha, hlo, hhi, hend⟩ := hb
  have hc : ContinuousOn (sampledLoad N l 1) (Ioi 0) :=
    fun _ hz => (sampledLoad_differentiable N l 1 hz).continuousAt.continuousWithinAt
  obtain ⟨x, hx, heqx⟩ := intermediate_value_Ioo ha.2.le
    (hc.mono (fun _ hz => ha.1.trans_le hz.1)) ⟨hlo, hhi⟩
  obtain ⟨y, hy, heqy⟩ := intermediate_value_Ioo' hs1.le
    (hc.mono (fun _ hz => hs.trans_le hz.1)) ⟨hend, hhi⟩
  exact ⟨x, y, ⟨ha.1.trans hx.1, hx.2⟩, hy, heqx, heqy⟩

/-- All reconstructed roots satisfy a finite-grid localization inequality. -/
theorem root_product_bound {l U z : ℝ} {N : ℕ} (hn : 0 < N) (hl : l < U) (hu : U < 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hr : sampledLoad N l 1 z = U) :
    (N : ℝ) * z * (1 - l) * |z - continuumRoot l U| ≤ 1 := by
  have h := sub_pos.mpr (hl.trans hu)
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have he : (1 - l) * (z - continuumRoot l U) = sampled N z - (1 - z) := by
    simp only [sampledLoad, one_mul] at hr
    rw [continuumRoot, mul_sub, mul_div_cancel₀ _ h.ne']
    linarith
  have hbound := (le_div_iff₀ hn').mp (sampled_error z hz.1 hz.2 N hn)
  rw [← he, abs_mul, abs_of_pos h] at hbound
  have ha := mul_le_mul_of_nonneg_right (hbound.trans (sub_le_self _ hz.1.le)) hz.1.le
  rw [one_div_mul_cancel hz.1.ne'] at ha
  linarith only [ha]

theorem inner_root_bound {l U z : ℝ} {N : ℕ} (hn : 0 < N) (hl : l < U) (hu : U < 1)
    (hz : z ∈ Ioo 0 (continuumRoot l U / 2)) (hr : sampledLoad N l 1 z = U) :
    (N : ℝ) * z ≤ 2 / (1 - U) := by
  have h := (continuumRoot_spec hl hu).1
  have hpos := sub_pos.mpr (hl.trans hu)
  have hc : (1 - l) * continuumRoot l U = 1 - U := by
    rw [continuumRoot, mul_div_cancel₀ _ hpos.ne']
  have h₁ : z < 1 := hz.2.trans ((half_lt_self h.1).trans h.2)
  have h₂ : (1 - U) ≤ (1 - l) * |z - continuumRoot l U| * 2 := by
    rw [abs_of_neg (by linarith [hz.2, hz.1] : z - continuumRoot l U < 0)]
    linarith only [hc, mul_lt_mul_of_pos_left hz.2 hpos]
  rw [le_div_iff₀ (sub_pos.mpr hu)]
  linarith only [mul_le_mul_of_nonneg_left h₂ (mul_nonneg (Nat.cast_nonneg N) hz.1.le),
    root_product_bound hn hl hu ⟨hz.1, h₁⟩ hr]

theorem outer_root_bound {l U z : ℝ} {N : ℕ} (hn : 0 < N) (hl : l < U) (hu : U < 1)
    (hz : z ∈ Ioo (continuumRoot l U / 2) 1) (hr : sampledLoad N l 1 z = U) :
    (N : ℝ) * |z - continuumRoot l U| ≤ 2 / (1 - U) := by
  have hpos := sub_pos.mpr (hl.trans hu)
  have hc : (1 - l) * continuumRoot l U = 1 - U := by
    rw [continuumRoot, mul_div_cancel₀ _ hpos.ne']
  have h₁ := (half_pos (continuumRoot_spec hl hu).1.1).trans hz.1
  have h₂ : 1 - U ≤ 2 * (1 - l) * z := by
    linarith only [hc, mul_lt_mul_of_pos_left hz.1 hpos]
  rw [le_div_iff₀ (sub_pos.mpr hu)]
  linarith only [mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (Nat.cast_nonneg N) (abs_nonneg (z - continuumRoot l U))),
    root_product_bound hn hl hu ⟨h₁, hz.2⟩ hr]

private theorem branch_bound_limit {z : ℕ → ℝ} {a C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, (n : ℝ) * |z n - a| ≤ C) :
    Tendsto z atTop (𝓝 a) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hb : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (.of_forall (fun _ => dist_nonneg)) ?_
  filter_upwards [h, eventually_gt_atTop 0] with n hn hpos
  rw [Real.dist_eq, le_div_iff₀ (by positivity : (0 : ℝ) < n), mul_comm]
  exact hn

theorem inner_roots_tendsto {l U : ℝ} (hl : l < U) (hu : U < 1) {z : ℕ → ℝ}
    (h : ∀ᶠ n : ℕ in atTop,
      z n ∈ Ioo 0 (continuumRoot l U / 2) ∧ sampledLoad n l 1 (z n) = U) :
    Tendsto z atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨branch_bound_limit (C := 2 / (1 - U)) ?_, h.mono fun _ hz => hz.1.1⟩
  filter_upwards [h, eventually_gt_atTop 0] with n hz hn
  rw [sub_zero, abs_of_pos hz.1.1]
  exact inner_root_bound hn hl hu hz.1 hz.2

theorem outer_roots_tendsto {l U : ℝ} (hl : l < U) (hu : U < 1) {z : ℕ → ℝ}
    (h : ∀ᶠ n : ℕ in atTop,
      z n ∈ Ioo (continuumRoot l U / 2) 1 ∧ sampledLoad n l 1 (z n) = U) :
    Tendsto z atTop (𝓝 (continuumRoot l U)) := by
  apply branch_bound_limit (C := 2 / (1 - U))
  filter_upwards [h, eventually_gt_atTop 0] with n hz hn
  exact outer_root_bound hn hl hu hz.1 hz.2

end LeanPF.Wu
