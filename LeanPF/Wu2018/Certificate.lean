module

public import LeanPF.Wu2018.Calibration

/-! From a continuum energy bound to stress and two-solve material-gradient bounds.
U, s and g use the fixed reference energy, not the changing material energy. -/

@[expose] public section
namespace LeanPF.Wu
open Real Set

noncomputable def idealStress (l U g : ℝ) := (g-U)/(g-l)
noncomputable def idealEnergy (l U g : ℝ) := g-(g-U)^2/(g-l)
noncomputable def idealGradient (l U g : ℝ) := (U-l)/(g-l)^2

/-- X is the effective compliance increment divided by g. -/
theorem gap_identity {l U g X : ℝ} (hl : 0 < l) (hg : l < g) (hx : 0 ≤ X) :
    g * X / (1 + X) + U^2/(l+g*X) - idealEnergy l U g =
      (g-l)/g * (g + (l-g)/(1 + X)) * (U/(l+g*X) - idealStress l U g)^2 := by
  have hp := hl.trans hg
  have hd := sub_pos.mpr hg
  unfold idealEnergy idealStress
  field_simp
  ring

/-- Applies to both exact condensation and an independent displacement space
when its compliance is no larger than that from exact elimination. -/
theorem stress_gap {l U g X S : ℝ} (hl : 0 < l) (hg : l < g) (hx : 0 ≤ X)
    (hc : X / (1 + X) ≤ S) :
    ((g-l)*l/g) * (U/(l+g*X) - idealStress l U g)^2 ≤
      g*S + U^2/(l+g*X) - idealEnergy l U g := by
  have hp := hl.trans hg
  have hd := sub_pos.mpr hg
  have hm : l ≤ g + (l-g)/(1 + X) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith
  rw [show (g-l)*l/g = (g-l)/g*l by ring]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ (g-l)/g)) (sq_nonneg _)).trans ?_
  rw [← gap_identity hl hg hx,mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left hc hp.le]

/-- Comparison for any intact-end AC competitor with a positive minimum.
Q is the mechanically equilibrated compliance; the upper estimate is needed
for displacement spaces smaller than the continuum one. -/
theorem stress_gap_ac {l U g Q a b : ℝ} {y : ℝ → ℝ} (hl : 0 < l) (hg : l < g)
    (hab : a ≤ b) (hy : ∀ x ∈ Icc a b, y x ∈ Ioc (0 : ℝ) 1)
    (ha : y a = 1) (hb : y b = 1) (hd : AbsolutelyContinuousOnInterval y a b)
    (hv : IntervalIntegrable (fun x => deriv y x ^ 2) MeasureTheory.volume a b)
    (hQ : l ≤ Q) (hq : Q ≤ l + g * crackCompliance y a b) :
    ((g-l)*l/g) * (U/Q - idealStress l U g)^2 ≤
      g * crackSurface y a b + U^2/Q - idealEnergy l U g := by
  obtain ⟨h0,h1⟩ := intact_rod_bound_ac hab hy ha hb hd hv
  let X := (Q-l)/g
  have hp := hl.trans hg
  have hx : 0 ≤ X := div_nonneg (sub_nonneg.mpr hQ) hp.le
  have he : X ≤ crackCompliance y a b :=
    (div_le_iff₀ hp).mpr (by linarith)
  have hc : X/(1 + X) ≤ crackSurface y a b := by
    apply le_trans _ h1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h := stress_gap (U := U) hl hg hx hc
  rwa [show l+g*X = Q by unfold X; field_simp; ring] at h

theorem material_truncation {l U g h : ℝ} (hp : 0 < h) (hg : l + h < g) :
    (idealStress l U (g + h) - idealStress l U (g - h))/(2*h) - idealGradient l U g =
    (U-l)*h^2 / ((g-l)^2*((g-l)^2-h^2)) := by
  have h1 : 0 < g-l := by linarith
  have h2 : 0 < g+h-l := by linarith
  have h3 : 0 < g-h-l := by linarith
  have h4 : 0 < (g-l)^2-h^2 := by nlinarith
  unfold idealStress idealGradient
  field_simp
  ring

/-- An a posteriori estimate. D may be an adjoint or any other proposed derivative. -/
theorem gradient_certificate {l U g h sp sm ep em D : ℝ}
    (hp : 0 < h) (hg : l + h < g) (hu : l ≤ U)
    (hp' : |sp - idealStress l U (g + h)| ≤ ep)
    (hm' : |sm - idealStress l U (g - h)| ≤ em) :
    |D - idealGradient l U g| ≤ |D-(sp-sm)/(2*h)| + (ep+em)/(2*h) +
      (U-l)*h^2 / ((g-l)^2*((g-l)^2-h^2)) := by
  have hh : 0 ≤ (U-l)*h^2 / ((g-l)^2*((g-l)^2-h^2)) := by
    have : 0 < (g-l)^2-h^2 := by nlinarith
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)) (by positivity)
  have hm := (abs_sub (sp-idealStress l U (g + h)) (sm-idealStress l U (g - h))).trans
    (add_le_add hp' hm')
  have ht := div_le_div_of_nonneg_right hm (by positivity : 0 ≤ 2*h)
  rw [← abs_of_pos (by positivity : 0 < 2*h),← abs_div,abs_of_pos (by positivity : 0 < 2*h)] at ht
  have hd := abs_le.mp ht
  have he := material_truncation (U := U) hp hg
  have hs := abs_le.mp (le_refl |D-(sp-sm)/(2*h)|)
  rw [abs_le]
  simp only [div_eq_mul_inv] at hd he hs hh ⊢
  constructor <;> linarith

end LeanPF.Wu
