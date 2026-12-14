module

public import LeanPF.PhaseField.HigherOrder
public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Existence of inverse bands

A positive integrable density determines a continuous even profile by inverting its
primitive on the closed damage interval and setting the exterior to zero.
This makes the phase-field comparison theorem nonvacuous for real orders p ≥ 1.
-/

@[expose] public section

open Set Real MeasureTheory
open scoped Topology

namespace LeanPF.Wu

/-- Generic inverse construction. Only positivity on the open interval matters. -/
theorem inverseBand_exists {a g : ℝ → ℝ} {k m : ℝ} (hm : 0 < m)
    (hi : IntervalIntegrable (density a g k) volume 0 m)
    (hp : ∀ d ∈ Ioo 0 m, 0 < a d - k * g d) :
    let D := ∫ d in (0 : ℝ)..m, density a g k d
    0 < D ∧ ∃ u : ℝ → ℝ, InverseBand a g u k m D ∧ Continuous u ∧
      (∀ x : ℝ, u (-x) = u x) ∧ u 0 = m ∧ (∀ x : ℝ, 0 < x → u x < m) ∧
      (∀ x : ℝ, (∫ d in (0 : ℝ)..u x, density a g k d) = max 0 (D - |x|)) := by
  let F (s : ℝ) := ∫ d in (0 : ℝ)..s, density a g k d
  let D := F m
  have hi' {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ m) :
      IntervalIntegrable (density a g k) volume x y := by
    apply hi.mono_set
    rw [uIcc_of_le hxy, uIcc_of_le hm.le]
    exact Icc_subset_Icc hx hy
  have hc : ContinuousOn F (Icc 0 m) := by
    rw [← uIcc_of_le hm.le]
    exact intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hf : StrictMonoOn F (Icc 0 m) := by
    intro x hx y hy hxy
    have hi₁ := hi' hx.1 hxy.le hy.2
    have hi₀ := hi' le_rfl hx.1 hx.2
    have hp' : 0 < ∫ d in x..y, density a g k d := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on hi₁ (fun d hd => ?_) hxy
      exact one_div_pos.mpr (Real.sqrt_pos.mpr
        (hp d ⟨hx.1.trans_lt hd.1, hd.2.trans_le hy.2⟩))
    unfold F
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁]
    exact lt_add_of_pos_right _ hp'
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) m := left_mem_Icc.mpr hm.le
  have hm' : m ∈ Icc (0 : ℝ) m := right_mem_Icc.mpr hm.le
  have hf₀ : F 0 = 0 := by simp [F]
  have hD : 0 < D := hf₀ ▸ hf h₀ hm' hm
  let X (x : ℝ) := max 0 (D - |x|)
  have hex (x : ℝ) : ∃ d ∈ Icc 0 m, F d = X x := by
    apply intermediate_value_Icc hm.le hc
    rw [hf₀]
    exact ⟨le_max_left _ _, max_le hD.le (sub_le_self _ (abs_nonneg _))⟩
  let u (x : ℝ) := Classical.choose (hex x)
  have hu (x : ℝ) : u x ∈ Icc 0 m := (Classical.choose_spec (hex x)).1
  have he (x : ℝ) : F (u x) = X x := (Classical.choose_spec (hex x)).2
  have hcont : Continuous u := by
    let U (x : ℝ) : Icc (0 : ℝ) m := ⟨u x, hu x⟩
    have hU : Continuous U := by
      apply (hc.domRestrict.isClosedEmbedding hf.injOn.injective).isInducing.continuous_iff.mpr
      have eq : ((Icc 0 m).domRestrict F) ∘ U = X := funext he
      rw [eq]
      exact continuous_const.max (continuous_const.sub continuous_abs)
    exact continuous_subtype_val.comp hU
  refine ⟨hD, u, ?_, hcont, ?_, ?_, ?_, he⟩
  · refine ⟨hD.le, fun x _ => hu x, ?_, fun s hs => hi' le_rfl hs.1.le hs.2, ?_⟩
    · intro x hx
      rw [← hf.lt_iff_lt h₀ (hu x), he, hf₀]
      simp [X, abs_of_nonneg hx, sub_pos, D, F]
    · intro s hs x hx
      have hs' : s ∈ Icc (0 : ℝ) m := ⟨hs.1.le, hs.2⟩
      have hfs : 0 < F s := hf₀ ▸ hf h₀ hs' hs.1
      change s ≤ u x ↔ x ≤ D - F s
      rw [← hf.le_iff_le hs' (hu x), he]
      unfold X
      rw [abs_of_nonneg hx, le_max_iff, or_iff_right (not_le.mpr hfs)]
      constructor <;> intro h <;> linarith only [h]
  · intro x
    apply hf.injOn (hu _) (hu _)
    simp [he, X]
  · apply hf.injOn (hu _) hm'
    rw [he]
    simp [X, max_eq_right hD.le, D]
  · intro x hx
    rw [← hf.lt_iff_lt (hu _) hm', he]
    exact max_lt hD (sub_lt_self D (abs_pos.mpr hx.ne'))

/-- Existence for W24 with the optimal geometry. Each original integral is finite. -/
theorem higher_inverse_exists {p z : ℝ} (hp : 1 ≤ p) (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 < transformedWidth p z ∧
    ∃ u : ℝ → ℝ,
      InverseBand α (powerDissipation p) u (z ^ (2 * p)) (1 - z) (transformedWidth p z) ∧
      Continuous u ∧ (∀ x : ℝ, u (-x) = u x) ∧ u 0 = 1 - z ∧
      (∀ x : ℝ, 0 < x → u x < 1 - z) ∧
      (∀ x : ℝ, (∫ d in (0 : ℝ)..u x, density α (powerDissipation p) (z ^ (2 * p)) d) =
        max 0 (transformedWidth p z - |x|)) := by
  have hm := sub_pos.mpr hz.2
  have eq : EqOn (widthOriginal p z) (density α (powerDissipation p) (z ^ (2 * p)))
      (Ioo 0 (1 - z)) := fun _ hd => widthOriginal_eq_density hp hz.1.le hd
  obtain ⟨hi, he⟩ := width_change hp hz
  rw [← he, intervalIntegral.integral_congr_Ioo_of_le hm.le eq]
  refine inverseBand_exists hm ?_ (fun _ hd => width_radicand_pos hp hz.1.le hd)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hm.le] at hi ⊢
  exact hi.congr_fun eq measurableSet_Ioo

/-- On the open half-band the primitive relation implies both the descending
first integral and the second-order active equation. Neither is postulated. -/
theorem InverseBand.active {a g u : ℝ → ℝ} {k m D : ℝ}
    (h : InverseBand a g u k m D) (hc : Continuous u)
    (hu : ∀ x : ℝ, 0 < x → u x < m)
    (he : ∀ x : ℝ, (∫ d in (0 : ℝ)..u x, density a g k d) = max 0 (D - |x|))
    (hp : ∀ d ∈ Ioo 0 m, 0 < a d - k * g d)
    (ha : ∀ d ∈ Ioo 0 m, DifferentiableAt ℝ a d)
    (hg : ∀ d ∈ Ioo 0 m, DifferentiableAt ℝ g d)
    {x : ℝ} (hx : x ∈ Ioo 0 D) :
    HasDerivAt u (-√(a (u x) - k * g (u x))) x ∧
    HasDerivAt (deriv u) ((deriv a (u x) - k * deriv g (u x)) / 2) x := by
  let H (d : ℝ) := a d - k * g d
  have dH (d : ℝ) (hd : d ∈ Ioo 0 m) :
      HasDerivAt H (deriv a d - k * deriv g d) d :=
    (ha d hd).hasDerivAt.sub ((hg d hd).hasDerivAt.const_mul k)
  have hdens : ContinuousOn (density a g k) (Ioo 0 m) := by
    intro d hd
    exact (continuousAt_const.div (dH d hd).continuousAt.sqrt
      (Real.sqrt_pos.mpr (hp d hd)).ne').continuousWithinAt
  have hm (s : ℝ) (hs : s ∈ Ioo 0 D) : u s ∈ Ioo 0 m :=
    ⟨(h.support s hs.1.le).mpr hs.2, hu s hs.1⟩
  have du (s : ℝ) (hs : s ∈ Ioo 0 D) : HasDerivAt u (-√(H (u s))) s := by
    have hs' := hm s hs
    have hf := intervalIntegral.integral_hasDerivAt_right (h.integrable (u s) ⟨hs'.1, hs'.2.le⟩)
      (hdens.stronglyMeasurableAtFilter isOpen_Ioo _ hs')
      (hdens.continuousAt (isOpen_Ioo.mem_nhds hs'))
    have hne : density a g k (u s) ≠ 0 := (one_div_pos.mpr (Real.sqrt_pos.mpr (hp _ hs'))).ne'
    have hd := HasDerivAt.of_comp_left hc.continuousAt hf ((hasDerivAt_id' s).const_sub D)
      hne (by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
        simp only [Function.comp_apply, he, abs_of_nonneg ht.1.le,
          max_eq_right (sub_nonneg.mpr ht.2.le)])
    exact hd.congr_deriv (by simp [density, H])
  refine ⟨du x hx, ?_⟩
  have hx' := hm x hx
  have hn : 0 < H (u x) := hp _ hx'
  have hs := (((dH (u x) hx').comp x (du x hx)).sqrt hn.ne').neg
  apply (hs.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact (du t ht).deriv
  · have hpos := Real.sqrt_pos.mpr hn
    simp only [Function.comp_apply]
    field_simp

/-- Real orders p ≥ 1 have actual continuous inverse profiles satisfying the
normalized W24 active equation throughout the open half-band. -/
theorem higher_active_exists {p z : ℝ} (hp : 1 ≤ p) (hz : z ∈ Ioo (0 : ℝ) 1) :
    ∃ u : ℝ → ℝ,
      InverseBand α (powerDissipation p) u (z ^ (2 * p)) (1 - z) (transformedWidth p z) ∧
      Continuous u ∧ (∀ x : ℝ, u (-x) = u x) ∧ u 0 = 1 - z ∧
      (∀ x : ℝ, 0 < x → u x < 1 - z) ∧
      (∀ x ∈ Ioo 0 (transformedWidth p z),
        HasDerivAt u (-√(α (u x) - z ^ (2 * p) * powerDissipation p (u x))) x ∧
        HasDerivAt (deriv u)
          (1 - u x - z ^ (2 * p) * deriv (powerDissipation p) (u x) / 2) x) := by
  obtain ⟨_, u, h, hc, he, h0, hu, hF⟩ := higher_inverse_exists hp hz
  refine ⟨u, h, hc, he, h0, hu, ?_⟩
  have hg (d : ℝ) (hd : d ∈ Ioo 0 (1 - z)) : DifferentiableAt ℝ (powerDissipation p) d := by
    have hpos : 0 < 1 - d := by linarith [hd.2, hz.1]
    exact ((alpha_hasDerivAt d).fun_div
      (((hasDerivAt_id' d).const_sub 1).rpow_const (p := 2 * p) (Or.inl hpos.ne'))
      (Real.rpow_pos_of_pos hpos _).ne').differentiableAt
  intro x hx
  have ha := h.active hc hu hF (fun _ hd => width_radicand_pos hp hz.1.le hd)
    (fun d _ => (alpha_hasDerivAt d).differentiableAt) hg hx
  exact ⟨ha.1, ha.2.congr_deriv (by rw [(alpha_hasDerivAt _).deriv]; ring)⟩

end LeanPF.Wu
