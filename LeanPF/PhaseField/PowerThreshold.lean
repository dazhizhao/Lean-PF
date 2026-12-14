module

public import LeanPF.PhaseField.InverseExistence
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# A sharp geometric threshold for the normalized power-law family

Orders below one extend the parameter domain of W24. The comparison concerns
inverse profiles, without assuming physically admissible opening laws for p < 1.
-/

@[expose] public section

open Set Real MeasureTheory

namespace LeanPF.Wu

/-- The secant comparison reverses for strictly concave powers. -/
theorem secantP_strictAnti {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    StrictAntiOn (secantP p) (Icc 0 1) := by
  intro x hx y hy hxy
  have hx1 := hxy.trans_le hy.2
  have hc := Real.strictConcaveOn_rpow hp hp1
  rcases hy.2.eq_or_lt with he|he
  · rw [he, secantP_one]
    have hs := hc.lt_slope_of_hasDerivAt hx.1 (show (1 : ℝ) ∈ Ici 0 from zero_le_one)
      hx1 (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero))
    rw [secantP, dslope_of_ne _ hx1.ne, slope_comm]
    simpa only [Real.one_rpow, mul_one] using hs
  · rw [secantP, dslope_of_ne _ hx1.ne, dslope_of_ne _ he.ne,
      slope_def_field, slope_def_field]
    exact hc.secant_strict_mono (show (1 : ℝ) ∈ Ici 0 from zero_le_one) hx.1 hy.1 hx1.ne he.ne hxy

/-- Subunit powers produce strict shrinkage as z decreases. -/
theorem transformedWidth_strictMono {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    StrictMonoOn (transformedWidth p) (Icc 0 1) := by
  intro x hx y hy hxy
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.pi_div_two_pos (widthDensity_continuous_of_pos hp hx).continuousOn
    (widthDensity_continuous_of_pos hp hy).continuousOn ?_ ?_
  · intro s _
    apply Real.sqrt_le_sqrt
    exact inv_anti₀ (secantP_pos_of_pos hp (widthRatio_mem hy s))
      ((secantP_strictAnti hp hp1).antitoneOn (widthRatio_mem hx s)
        (widthRatio_mem hy s) (widthRatio_mono hx hy hxy.le s))
  · refine ⟨π / 2, ⟨Real.pi_div_two_pos.le, le_rfl⟩, ?_⟩
    apply Real.sqrt_lt_sqrt (inv_nonneg.mpr (secantP_pos_of_pos hp (widthRatio_mem hx _)).le)
    apply inv_strictAnti₀ (secantP_pos_of_pos hp (widthRatio_mem hy _))
    apply secantP_strictAnti hp hp1 (widthRatio_mem hx _) (widthRatio_mem hy _)
    rw [widthRatio_at_end, widthRatio_at_end]
    nlinarith [hx.1]

/-- A sharp pairwise threshold for the original singular integrals.
Integrability on both intervals is supplied by width_change_pos. -/
theorem width_threshold {p z w : ℝ} (hp : 0 < p) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) (hwz : w < z) :
    (∫ d in (0 : ℝ)..1 - z, widthOriginal p z d) ≤
      (∫ d in (0 : ℝ)..1 - w, widthOriginal p w d) ↔ 1 ≤ p := by
  rw [(width_change_pos hp hz).2, (width_change_pos hp hw).2]
  have hz' := Ioo_subset_Icc_self hz
  have hw' := Ioo_subset_Icc_self hw
  constructor
  · intro h
    by_contra! hlt
    exact (not_le.mpr (transformedWidth_strictMono hp hlt hw' hz' hwz)) h
  · exact fun h => transformedWidth_antitone h hw' hz' hwz.le

/-- The assumptions are realized at each partial peak, including orders below one. -/
theorem power_inverse_exists {p z : ℝ} (hp : 0 < p) (hz : z ∈ Ioo (0 : ℝ) 1) :
    ∃ u : ℝ → ℝ,
      InverseBand α (powerDissipation p) u (z ^ (2 * p)) (1 - z) (transformedWidth p z) ∧
      Continuous u ∧ (∀ x : ℝ, u (-x) = u x) ∧ u 0 = 1 - z ∧
      (∀ x : ℝ, 0 < x → u x < 1 - z) := by
  have hm := sub_pos.mpr hz.2
  have eq : EqOn (widthOriginal p z) (density α (powerDissipation p) (z ^ (2 * p)))
      (Ioo 0 (1 - z)) := fun _ hd => widthOriginal_eq_density_of_pos hp hz.1.le hd
  obtain ⟨hi, he⟩ := width_change_pos hp hz
  rw [← he, intervalIntegral.integral_congr_Ioo_of_le hm.le eq]
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hm.le] at hi
  have hi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le hm.le).mpr
    (hi.congr_fun eq measurableSet_Ioo)
  obtain ⟨_, u, h, hc, heven, h0, hs, _⟩ := inverseBand_exists hm hi'
    (fun _ hd => width_radicand_pos_of_pos hp hz.1.le hd)
  exact ⟨u, h, hc, heven, h0, hs⟩

/-- Pointwise order for any two distinct partial peaks is equivalent to p ≥ 1.
Each peak is attained at the center alone. -/
theorem pointwise_threshold {p z w D F : ℝ} {u v : ℝ → ℝ} (hp : 0 < p)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) (hwz : w < z)
    (hu : InverseBand α (powerDissipation p) u (z ^ (2 * p)) (1 - z) D)
    (hv : InverseBand α (powerDissipation p) v (w ^ (2 * p)) (1 - w) F)
    (hu0 : u 0 = 1 - z) (hup : ∀ x : ℝ, 0 < x → u x < 1 - z)
    (hv0 : v 0 = 1 - w) (hvp : ∀ x : ℝ, 0 < x → v x < 1 - w) :
    (∀ x : ℝ, 0 ≤ x → u x ≤ v x) ↔ 1 ≤ p := by
  have hD : D = ∫ d in (0 : ℝ)..1 - z, widthOriginal p z d := by
    rw [hu.full_integral (sub_pos.mpr hz.2) hu0 hup]
    exact intervalIntegral.integral_congr_Ioo_of_le (sub_nonneg.mpr hz.2.le)
      (fun _ hd => (widthOriginal_eq_density_of_pos hp hz.1.le hd).symm)
  have hF : F = ∫ d in (0 : ℝ)..1 - w, widthOriginal p w d := by
    rw [hv.full_integral (sub_pos.mpr hw.2) hv0 hvp]
    exact intervalIntegral.integral_congr_Ioo_of_le (sub_nonneg.mpr hw.2.le)
      (fun _ hd => (widthOriginal_eq_density_of_pos hp hw.1.le hd).symm)
  constructor
  · intro h
    rw [← width_threshold hp hz hw hwz, ← hD, ← hF]
    by_contra! hlt
    have hpos := (hu.support F hv.width).mpr hlt
    exact lt_irrefl F ((hv.support F hv.width).mp (hpos.trans_le (h F hv.width)))
  · exact fun h => (higher_ordered h hz hw hwz.le hu hv hu0 hup hv0 hvp).2

end LeanPF.Wu
