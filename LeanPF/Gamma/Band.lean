module

public import LeanPF.Gamma.Energy
public import LeanPF.Gamma.Cell

/-! # Recovery on a finite interval in physical coordinates

The positive-integrity solution in dimensionless coordinates is rescaled in
space and in displacement. The displacement scale can have either sign.
-/

@[expose] public section

namespace LeanPF.Gamma

open Real MeasureTheory Set LeanPF.Wu

variable {E G b A a d U V l s : ℝ}

private theorem scale_relation (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hs : s = sqrt (2 * E * G / (π * A)) * |V - U| / (2 * G)) :
    (V - U) ^ 2 = (2 * π * A * G / E) * s ^ 2 := by
  rw [hs, div_pow, mul_pow, sq_sqrt (by positivity), sq_abs]
  field_simp

private theorem scaled_stiffness {B r : ℝ} (hb : 0 < b) (hA : 0 < A)
    (hl : l / (B - -B) = b / (π * A)) (hr : r ∈ Icc (0 : ℝ) 1) :
    localStiff l (-B) B r = π * A / b * (r ^ 2 / (r ^ 2 + A / b * (1 - r ^ 2))) := by
  have H := denominator hb hA hr
  unfold localStiff
  rw [hl, show b / (π * A) * r ^ 2 + (1 - r ^ 2) / π =
    (b / (π * A)) * (r ^ 2 + A / b * (1 - r ^ 2)) by field_simp]
  field_simp

/-- A signed displacement factor R converts the Phase 2 coordinate into physical units.
Both the displacement and integrity are evaluated at t = x / b + c. -/
theorem rescaled_energy {B R c : ℝ} {w y : ℝ → ℝ}
    (hE : 0 < E) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B)
    (hl : l / (B - -B) = b / (π * A)) (hR : R ^ 2 = 2 * π * A * G / E)
    (ha : a / b + c = -B) (hd : d / b + c = B)
    (hw : ContDiff ℝ 1 w) (hy : ContDiff ℝ 1 y)
    (hr : ∀ t, y t ∈ Icc (0 : ℝ) 1) (u₀ : ℝ) :
    (∫ x in a..d, density E G b A (fun x => u₀ + R * w (x / b + c))
      (fun x => y (x / b + c)) x) =
        G * (crackSurface y (-B) B + elasticCost l (deriv w) y (-B) B) := by
  let t := fun x : ℝ => x / b + c
  let S := fun z => (1 - y z ^ 2) + deriv y z ^ 2
  let D := fun z => localStiff l (-B) B (y z) * deriv w z ^ 2
  let H := fun z => S z / π + D z
  have hY := contDiff_one_iff_deriv.mp hy
  have hW := contDiff_one_iff_deriv.mp hw
  have hp (x : ℝ) : HasDerivAt t (1 / b) x :=
    ((hasDerivAt_id' x).div_const b).add_const c
  have hS : Continuous S := (continuous_const.sub (hy.continuous.pow 2)).add (hY.2.pow 2)
  have hl' : 0 < l := by
    rw [← div_pos_iff_of_pos_right (by linarith : 0 < B - -B), hl]
    positivity
  have hD : IntervalIntegrable D volume (-B) B := elasticCost_integrable hl'
    (by linarith) (fun t _ => hr t) hy.continuous.continuousOn
    ((hW.2.pow 2).intervalIntegrable _ _)
  calc
    _ = ∫ x in a..d, G / b * H (x / b + c) := by
      apply intervalIntegral.integral_congr
      intro x _
      have hw' : deriv (fun x => u₀ + R * w (x / b + c)) x =
          R * (deriv w (t x) * (1 / b)) :=
        ((((hW.1 (t x)).hasDerivAt.comp x (hp x)).const_mul R).const_add u₀).deriv
      have hy' : deriv (fun x => y (x / b + c)) x = deriv y (t x) * (1 / b) :=
        ((hY.1 (t x)).hasDerivAt.comp x (hp x)).deriv
      unfold density
      rw [hw', hy', mul_pow R, hR]
      dsimp only [H, S, D, t]
      rw [scaled_stiffness hb hA hl (hr _)]
      have := denominator hb hA (hr (x / b + c))
      field_simp
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div_add H hb.ne',
        ha, hd, smul_eq_mul]
      unfold H
      rw [intervalIntegral.integral_add ((hS.intervalIntegrable _ _).div_const π) hD,
        intervalIntegral.integral_div, ← mul_assoc, div_mul_cancel₀ _ hb.ne']
      rfl

private theorem confined {q R : ℝ} (hx : q ∈ Icc 0 s) (h : U + R * s = V) :
    U + R * q ∈ uIcc U V := by
  rcases le_total 0 R with hr | hr
  · exact mem_uIcc_of_le (le_add_of_nonneg_right (mul_nonneg hr hx.1))
      (by rw [← h]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx.2 hr))
  exact mem_uIcc_of_ge (by rw [← h]; exact add_le_add le_rfl (mul_le_mul_of_nonpos_left hx.2 hr))
    (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hr hx.1))

private theorem smooth_pair {u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (h : ∀ x ∈ Icc a d, v x ∈ Icc (0 : ℝ) 1) : Admissible a d u v :=
  ⟨h, hu.contDiffOn.absolutelyContinuousOnInterval, hv.contDiffOn.absolutelyContinuousOnInterval,
    ((contDiff_one_iff_deriv.mp hu).2.pow 2).intervalIntegrable _ _,
    ((contDiff_one_iff_deriv.mp hv).2.pow 2).intervalIntegrable _ _⟩

/-- A partial cohesive band realizes the cell cost, with both end traces intact.
The construction allows either sign of the displacement increment. -/
theorem cell_band (hE : 0 < E) (hG : 0 < G) (hb : 0 < b) (hA : 0 < A)
    (had : a < d) (fit : π * b ≤ d - a) (hl : l = (d - a) / (π * A))
    (hs : s = sqrt (2 * E * G / (π * A)) * |V - U| / (2 * G)) (hls : l < s) (hs1 : s < 1) :
    ∃ u v, Admissible a d u v ∧ u a = U ∧ u d = V ∧ v a = 1 ∧ v d = 1 ∧
      (∀ x ∈ Icc a d, u x ∈ uIcc U V) ∧ (∫ x in a..d, density E G b A u v x) ≤ G * cost l s := by
  have hda := sub_pos.mpr had
  have hl0 : 0 < l := hl.symm ▸ div_pos hda (mul_pos pi_pos hA)
  have hs0 := hl0.trans hls
  have hl1 := hls.trans hs1
  let z := (1 - s) / (1 - l)
  have h1 := sub_pos.mpr hl1
  have hz : z ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hs1) h1, (div_lt_one h1).mpr (by linarith)⟩
  have he : s = 1 - (1 - l) * z := by unfold z; field_simp; ring
  let B := (d - a) / (2 * b)
  let c := -B - a / b
  let t := fun x : ℝ => x / b + c
  have hB : π / 2 ≤ B := by
    unfold B
    rw [le_div_iff₀ (by positivity)]
    linarith only [fit]
  have hB0 := pi_div_two_pos.trans_le hB
  have hBl : l / (B - -B) = b / (π * A) := by
    rw [hl, show B - -B = (d - a) / b by unfold B; ring]
    field_simp
  have ta : a / b + c = -B := by unfold c; ring
  have td : d / b + c = B := by unfold c B; ring
  let R := (V - U) / s
  have hr : R ^ 2 = 2 * π * A * G / E := by
    rw [show R = (V - U) / s by rfl, div_pow, scale_relation hE hG hA hs]
    field_simp
  have hUR : U + R * s = V := by unfold R; rw [div_mul_cancel₀ _ hs0.ne']; ring
  let y := equilibriumY z
  let w := equilibriumV l z B
  obtain ⟨_, hya, hyd, _, _, _, _, hU, hcost⟩ := equilibrium_attains hl0 hz hB he
  have hya' : y (t a) = 1 := by unfold t; rw [ta]; exact hya
  have hyd' : y (t d) = 1 := by unfold t; rw [td]; exact hyd
  have hwa : w (-B) = 0 := intervalIntegral.integral_same
  have hwd : w B = s := by change w B - w (-B) = s at hU; rwa [hwa, sub_zero] at hU
  have hy : ContDiff ℝ 1 y := contDiff_one_iff_deriv.mpr (equilibriumY_regularity hz)
  have hw : ContDiff ℝ 1 w := (equilibriumV_regularity hz).1
  have ht : ContDiff ℝ 1 t := (contDiff_id.div_const b).add contDiff_const
  have hm : Monotone w := by
    apply monotone_of_deriv_nonneg (contDiff_one_iff_deriv.mp hw).1
    intro x
    unfold w
    rw [(equilibriumV_regularity hz).2]
    exact (mul_pos hz.1 (localFlex_pos hl0 (by linarith) (equilibriumY_range hz x))).le
  have hrange (x : ℝ) : y x ∈ Icc (0 : ℝ) 1 :=
    ⟨(equilibriumY_range hz x).1.le,(equilibriumY_range hz x).2⟩
  refine ⟨fun x => U + R * w (t x), fun x => y (t x), smooth_pair
    (contDiff_const.add (contDiff_const.mul (hw.comp ht))) (hy.comp ht) (fun x _ => hrange _),
    ?_, ?_, hya', hyd', ?_, ?_⟩
  · simp [t,ta,hwa]
  · simpa only [t,td,hwd] using hUR
  · intro x hx
    have tm : Monotone t := fun _ _ h =>
      add_le_add (div_le_div_of_nonneg_right h hb.le) le_rfl
    apply confined _ hUR
    have hleft := hm (tm hx.1)
    have hright := hm (tm hx.2)
    unfold t at *
    rw [ta,hwa] at hleft
    rw [td,hwd] at hright
    exact ⟨hleft, hright⟩
  · apply le_of_eq
    unfold t
    rw [rescaled_energy hE hb hA hB0 hBl hr ta td hw hy hrange]
    change G * (crackSurface (equilibriumY z) (-B) B +
      elasticCost l (deriv (equilibriumV l z B)) (equilibriumY z) (-B) B) = _
    rw [hcost, cost, ite_eq_left hl1, ite_eq_right (not_le.mpr hls),
      ite_eq_left hs1]
    unfold z
    ring

/-- The intact affine field realizes every elastic cell, including the long-rod case. -/
theorem cell_elastic (hE : 0 < E) (hG : 0 < G) (_hb : 0 < b) (hA : 0 < A)
    (had : a < d) (hl : l = (d - a) / (π * A))
    (hs : s = sqrt (2 * E * G / (π * A)) * |V - U| / (2 * G)) (hc : cost l s = s ^ 2 / l) :
    ∃ u v, Admissible a d u v ∧ u a = U ∧ u d = V ∧ v a = 1 ∧ v d = 1 ∧
      (∀ x ∈ Icc a d, u x ∈ uIcc U V) ∧ (∫ x in a..d, density E G b A u v x) ≤ G * cost l s := by
  let R := (V - U) / (d - a)
  let u := fun x => U + R * (x - a)
  have hd := sub_pos.mpr had
  have hUR : U + R * (d - a) = V := by unfold R; rw [div_mul_cancel₀ _ hd.ne']; ring
  have hu : ContDiff ℝ 1 u := by unfold u; fun_prop
  have du (x : ℝ) : deriv u x = R := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' x).sub_const a).const_mul R).const_add U).deriv
  refine ⟨u, fun _ => 1, smooth_pair hu contDiff_const (by intro x _; simp),
    ?_, hUR, rfl, rfl, ?_, ?_⟩
  · simp [u]
  · intro x hx
    exact confined ⟨sub_nonneg.mpr hx.1, sub_le_sub hx.2 le_rfl⟩ hUR
  · apply le_of_eq
    have he (x : ℝ) : density E G b A u (fun _ => 1) x = E / 2 * R ^ 2 := by
      simp [density, du]
    simp_rw [he]
    rw [intervalIntegral.integral_const, smul_eq_mul, hc, hl]
    unfold R
    rw [div_pow, scale_relation hE hG hA hs]
    field_simp


end LeanPF.Gamma
