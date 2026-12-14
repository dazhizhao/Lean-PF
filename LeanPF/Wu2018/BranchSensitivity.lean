module

public import LeanPF.Wu2018.Branches
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Regular displacement levels and implicit sensitivities

A single null set of levels suffices for all finite meshes. On the complement,
a low-high-low bracket produces two simple roots with opposite material gradients.
The load stays fixed while the work of separation changes at constant peak traction.
-/

@[expose] public section

namespace LeanPF.Wu
open Real Filter Set MeasureTheory
open scoped Topology

theorem sampledLoad_hasDerivAt (N : ℕ) (l g : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (sampledLoad N l g) (l + g * deriv (sampled N) z) z := by
  have h := ((hasDerivAt_id' z).const_mul l).add
    ((sampled_differentiable N hz).hasDerivAt.const_mul g)
  rw [mul_one] at h
  exact h

/-- Sard's theorem in dimension one excludes critical values on every mesh simultaneously. -/
theorem regular_loads (l : ℝ) :
    ∀ᵐ U : ℝ, ∀ N : ℕ, ∀ z : ℝ, 0 < z → sampledLoad N l 1 z = U →
      deriv (sampledLoad N l 1) z ≠ 0 := by
  rw [ae_all_iff]
  intro N
  let f := sampledLoad N l 1
  let S := {z : ℝ | 0 < z ∧ deriv f z = 0}
  have hs : ∀ z ∈ S, HasDerivAt f 0 z := by
    intro z hz
    exact (sampledLoad_differentiable N l 1 hz.1).hasDerivAt.congr_deriv hz.2
  have hn : volume (f '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun z hz => (hs z hz).hasDerivWithinAt.hasFDerivWithinAt)
    intro z _
    simp
  rw [ae_iff]
  apply measure_mono_null _ hn
  intro U hU
  change ¬ (∀ z : ℝ, 0 < z → sampledLoad N l 1 z = U → deriv (sampledLoad N l 1) z ≠ 0) at hU
  push Not at hU
  obtain ⟨z, hz, he, hd⟩ := hU
  exact ⟨z, ⟨hz, hd⟩, he⟩

/-- A leftmost upward crossing has nonnegative derivative even at a critical level. -/
private theorem upcross {f : ℝ → ℝ} {a b U : ℝ} (hab : a < b)
    (hd : ∀ z ∈ Icc a b, DifferentiableAt ℝ f z)
    (ha : f a < U) (hb : U < f b) :
    ∃ z ∈ Ioo a b, f z = U ∧ 0 ≤ deriv f z := by
  have hc : ContinuousOn f (Icc a b) :=
    fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hcompact : IsCompact {z ∈ Icc a b | U ≤ f z} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le continuousOn_const hc) (fun _ hz => hz.1)
  obtain ⟨z, ⟨hz, hh⟩, hmin⟩ := hcompact.exists_isMinOn
    ⟨b, right_mem_Icc.mpr hab.le, hb.le⟩ continuousOn_id
  have hleft : ∀ x ∈ Ico a z, f x < U := by
    intro x hx
    exact lt_of_not_ge (fun h => hx.2.not_ge
      (isMinOn_iff.mp hmin x ⟨⟨hx.1,hx.2.le.trans hz.2⟩, h⟩))
  have hz₁ : a < z := lt_of_le_of_ne hz.1 (by intro e; rw [← e] at hh; linarith)
  have he : f z = U := by
    apply le_antisymm _ hh
    by_contra! h
    obtain ⟨x, hx, eq⟩ := intermediate_value_Ioo hz₁.le
      (hc.mono (Icc_subset_Icc_right hz.2)) ⟨ha,h⟩
    exact (hleft x ⟨hx.1.le,hx.2⟩).ne eq
  have hz₂ : z < b := lt_of_le_of_ne hz.2 (by intro e; rw [e] at he; linarith)
  refine ⟨z, ⟨hz₁,hz₂⟩, he, ?_⟩
  apply ge_of_tendsto ((hd z hz).hasDerivAt.tendsto_slope.mono_left (nhdsLT_le_nhdsNE z))
  filter_upwards [Ioo_mem_nhdsLT hz₁] with x hx
  rw [slope_def_field, he]
  exact (div_pos_of_neg_of_neg (sub_neg.mpr (hleft x ⟨hx.1.le,hx.2⟩))
    (sub_neg.mpr hx.2)).le

/-- For every sufficiently fine grid and every regular fixed load in the target range,
there is a pair of separated simple roots with opposite displacement slopes. -/
theorem regular_two_roots (l : ℝ) :
    ∀ᵐ U : ℝ, l < U → U < 1 → 2 / π < U →
      ∀ᶠ N : ℕ in atTop, ∃ x y : ℝ,
        x ∈ Ioo 0 (continuumRoot l U / 2) ∧ y ∈ Ioo (continuumRoot l U / 2) 1 ∧
        sampledLoad N l 1 x = U ∧ sampledLoad N l 1 y = U ∧
        0 < l + deriv (sampled N) x ∧ l + deriv (sampled N) y < 0 := by
  filter_upwards [regular_loads l] with U hreg
  intro hl hu he
  have h := (continuumRoot_spec hl hu).1
  have hs := half_pos h.1
  have hs1 := (half_lt_self h.1).trans h.2
  filter_upwards [branch_bracket hl hu he] with N hb
  obtain ⟨a, ha, hlo, hhi, hend⟩ := hb
  obtain ⟨x,hx,ex,dx⟩ := upcross ha.2
    (fun _ hz => sampledLoad_differentiable N l 1 (ha.1.trans_le hz.1)) hlo hhi
  obtain ⟨y,hy,ey,dy⟩ := upcross (f := -(sampledLoad N l 1)) (U := -U) hs1
    (fun _ hz => (sampledLoad_differentiable N l 1 (hs.trans_le hz.1)).neg)
    (neg_lt_neg hhi) (neg_lt_neg hend)
  have hx0 := ha.1.trans hx.1
  have hy0 := hs.trans hy.1
  simp only [Pi.neg_apply, neg_inj] at ey
  have hdx := lt_of_le_of_ne dx (hreg N x hx0 ex).symm
  rw [(sampledLoad_differentiable N l 1 hy0).hasDerivAt.neg.deriv] at dy
  have hdy := lt_of_le_of_ne (neg_nonneg.mp dy) (hreg N y hy0 ey)
  rw [(sampledLoad_hasDerivAt N l 1 hx0).deriv, one_mul] at hdx
  rw [(sampledLoad_hasDerivAt N l 1 hy0).deriv, one_mul] at hdy
  exact ⟨x, y, ⟨hx0,hx.2⟩, hy, ex, ey, hdx, hdy⟩

theorem sampled_CD (N : ℕ) {z : ℝ} (hz : 0 < z) :
    ContDiffAt ℝ 1 (sampled N) z := by
  have hi (t : ℝ) : ContDiffAt ℝ 1 (fun x => invY x t) z := by
    have h := opening_denom_pos z t hz
    have hd : ContDiffAt ℝ 1 (fun x => 1 - (1-x^2)*cos t^2) z := by fun_prop
    exact contDiffAt_const.div (hd.sqrt h.ne') (Real.sqrt_pos.mpr h).ne'
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro i _
  exact contDiffAt_id.mul
    (((hi (node N i)).mul (hi (node N (i+1)))).sub contDiffAt_const)

/-- Material response at fixed U, obtained by locally inverting the map
z ↦ (U - l*z)/W_N(z) at a nondegenerate level. -/
theorem material_inverse {N : ℕ} {l g z U : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hroot : sampledLoad N l g z = U) (hw : sampled N z ≠ 0)
    (hs : l + g * deriv (sampled N) z ≠ 0) :
    ∃ Z : ℝ → ℝ, Z g = z ∧
      (∀ᶠ a in 𝓝 g, Z a ∈ Ioo (0 : ℝ) 1 ∧ sampledLoad N l a (Z a) = U) ∧
      HasStrictDerivAt Z (-sampled N z / (l + g * deriv (sampled N) z)) g := by
  let Q (x : ℝ) := (U - l * x) / sampled N x
  have eq : U - l * z = g * sampled N z := by unfold sampledLoad at hroot; linarith
  have hQ : Q z = g := by unfold Q; rw [eq]; exact mul_div_cancel_right₀ _ hw
  have hD : HasStrictDerivAt Q (-(l + g * deriv (sampled N) z) / sampled N z) z := by
    have h := (((hasStrictDerivAt_id z).const_mul l).const_sub U).div
      ((sampled_CD N hz.1).hasStrictDerivAt_deriv one_ne_zero) hw
    apply h.congr_deriv
    simp only [id_eq, mul_one, eq]
    field_simp
    ring
  have hne := div_ne_zero (neg_ne_zero.mpr hs) hw
  let Z := hD.localInverse Q _ z hne
  have hZ : Z g = z := by rw [← hQ]; exact (hD.eventually_left_inverse hne).self_of_nhds
  have hd : HasStrictDerivAt Z (-sampled N z / (l + g * deriv (sampled N) z)) g := by
    have h := hD.to_localInverse hne
    rw [hQ] at h
    apply h.congr_deriv
    rw [inv_div, div_neg, neg_div]
  have he : ∀ᶠ a in 𝓝 g, Q (Z a) = a := by
    rw [← hQ]
    exact hD.eventually_right_inverse hne
  have ht : Tendsto Z (𝓝 g) (𝓝 z) := hZ ▸ hd.hasDerivAt.continuousAt.tendsto
  have hw' := ((sampled_differentiable N hz.1).continuousAt.tendsto.comp ht).eventually
    (isOpen_ne.mem_nhds hw)
  refine ⟨Z, hZ, ?_, hd⟩
  filter_upwards [he, ht.eventually (isOpen_Ioo.mem_nhds hz), hw'] with a ha hza hwz
  change sampled N (Z a) ≠ 0 at hwz
  have hdiv := (div_eq_iff hwz).mp ha
  refine ⟨hza, ?_⟩
  unfold sampledLoad
  linarith only [hdiv]

/-- A genuine local solution as the material factor varies near 1. -/
def MaterialBranch (N : ℕ) (l U : ℝ) (Z : ℝ → ℝ) : Prop :=
  (∀ᶠ g in 𝓝 (1 : ℝ), Z g ∈ Ioo (0 : ℝ) 1 ∧ sampledLoad N l g (Z g) = U) ∧
  HasStrictDerivAt Z (-sampled N (Z 1) / (l + deriv (sampled N) (Z 1))) 1

/-- For almost every fixed load in the open window, all sufficiently fine
reconstructions have genuine local inverse branches with opposite material gradients. -/
theorem opposite_gradients {l : ℝ} (hl0 : 0 ≤ l) :
    ∀ᵐ U : ℝ, l < U → U < 1 → 2 / π < U →
      ∀ᶠ N : ℕ in atTop, ∃ X Y : ℝ → ℝ,
        MaterialBranch N l U X ∧ MaterialBranch N l U Y ∧
        X 1 ∈ Ioo 0 (continuumRoot l U / 2) ∧ Y 1 ∈ Ioo (continuumRoot l U / 2) 1 ∧
        deriv X 1 < 0 ∧ 0 < deriv Y 1 := by
  filter_upwards [regular_two_roots l] with U h
  intro hl hu he
  filter_upwards [h hl hu he] with N hb
  obtain ⟨x,y,hx,hy,ex,ey,dx,dy⟩ := hb
  have hr := (continuumRoot_spec hl hu).1
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1,hx.2.trans ((half_lt_self hr.1).trans hr.2)⟩
  have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨(half_pos hr.1).trans hy.1, hy.2⟩
  have pos (z : ℝ) (hz : z < 1) (eq : sampledLoad N l 1 z = U) : 0 < sampled N z := by
    unfold sampledLoad at eq
    linarith [mul_le_mul_of_nonneg_left hz.le hl0]
  have wx := pos x hx'.2 ex
  have wy := pos y hy'.2 ey
  obtain ⟨X,hX,hXr,hXd⟩ := material_inverse hx' ex wx.ne' (by simpa only [one_mul] using dx.ne')
  obtain ⟨Y,hY,hYr,hYd⟩ := material_inverse hy' ey wy.ne' (by simpa only [one_mul] using dy.ne)
  simp only [one_mul] at hXd hYd
  refine ⟨X,Y,⟨hXr,by rwa [hX]⟩,⟨hYr,by rwa [hY]⟩,hX.symm ▸ hx,hY.symm ▸ hy,?_,?_⟩
  · rw [hXd.hasDerivAt.deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos wx) dx
  · rw [hYd.hasDerivAt.deriv]
    exact div_pos_of_neg_of_neg (neg_neg_of_pos wy) dy

end LeanPF.Wu
