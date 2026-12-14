module

public import LeanPF.Wu2018.Response

/-! # Non-associated comparison keeping peak and integrated work fixed

Only the compliance changes. Damage is governed by the unmodified auxiliary function.
Neither an energy potential for this pair nor a prescribed target curve is assumed.
-/

@[expose] public section
namespace LeanPF.Wu
open Real Set MeasureTheory

/-- Normalized excess compliance in the variable r = α(d). -/
noncomputable def perturbed (c r : ℝ) := r/(1-r) + c*r*(2*r-1)

theorem perturbed_strict {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    StrictMonoOn (perturbed c) (Ico 0 1) := by
  intro x hx y hy hxy
  have hx' := sub_pos.mpr hx.2
  have hy' := sub_pos.mpr hy.2
  have h1 : 1 ≤ 1 / ((1-x)*(1-y)) := by
    rw [le_div_iff₀ (mul_pos hx' hy'),one_mul]
    simpa using mul_le_mul (show 1-x ≤ 1 by linarith [hx.1])
      (show 1-y ≤ 1 by linarith [hy.1]) hy'.le zero_le_one
  have h2 : 0 < 1 / ((1-x)*(1-y)) + c*(2*(x+y)-1) := by
    nlinarith [mul_nonneg hc.1 (add_nonneg hx.1 hy.1),hc.2]
  rw [← sub_pos,show perturbed c y - perturbed c x =
    (y-x)*(1/((1-x)*(1-y)) + c*(2*(x+y)-1)) by unfold perturbed; field_simp; ring]
  exact mul_pos (sub_pos.mpr hxy) h2

/-- W18 opening after t=x/b and division by 2G/F, with a modified cracking function. -/
noncomputable def altJump (c z : ℝ) :=
  2*z/π * ∫ t in (0 : ℝ)..π/2, perturbed c (α (profile z t))

noncomputable def curve (c z : ℝ) := 1-z + c/4*z*(1-z^2)*(1-3*z^2)

theorem perturbed_jump {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    IntervalIntegrable (fun t => perturbed c (α (profile z t))) volume 0 (π/2) ∧
    altJump c z = curve c z := by
  let B := 1-z^2
  have e : (fun t => perturbed c (α (profile z t))) =
      (fun t => kernel z t + (2*c*B^2*cos t^4 - c*B*cos t^2)) := by
    funext t
    rw [profile_alpha hz.1.le hz.2.le]
    unfold perturbed kernel B
    ring
  have ih := (kernel_continuous hz.1).intervalIntegrable (μ := volume) 0 (π/2)
  have ia := (show Continuous (fun t : ℝ => 2*c*B^2*cos t^4) by fun_prop).intervalIntegrable
    (μ := volume) 0 (π/2)
  have ib := (show Continuous (fun t : ℝ => c*B*cos t^2) by fun_prop).intervalIntegrable
    (μ := volume) 0 (π/2)
  have i4 : (∫ t in (0 : ℝ)..π/2, cos t^4) = 3*π/16 := by
    rw [show 4 = (2 : ℕ)+2 by decide, integral_cos_pow,integral_cos_sq]
    norm_num
    ring
  unfold altJump
  rw [e]
  refine ⟨ih.add (ia.sub ib),?_⟩
  rw [intervalIntegral.integral_add ih (ia.sub ib),intervalIntegral.integral_sub ia ib,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,i4,integral_cos_sq]
  unfold kernel
  rw [opening_integral z hz.1,cos_pi_div_two,sin_zero]
  have hn := hz.1
  unfold curve B
  field_simp
  ring

theorem curve_derivative (c z : ℝ) :
    HasDerivAt (curve c) (-1+c/4*(1-12*z^2+15*z^4)) z := by
  have h := hasDerivAt_id' z
  have h2 := hasDerivAt_pow 2 z
  have hp := (h.const_sub 1).add (((h.const_mul (c/4)).mul
    (h2.const_sub 1)).mul ((h2.const_mul 3).const_sub 1))
  apply hp.congr_deriv
  norm_num
  ring

theorem curve_strict {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    StrictAntiOn (curve c) (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold curve; fun_prop)
  intro x hx
  rw [(curve_derivative c x).deriv]
  have h := interior_subset hx
  have hx1 : x^2 ≤ 1 := by nlinarith [h.1,h.2]
  have ht : 1-12*x^2+15*x^4 ≤ 4 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx1)]
  nlinarith [mul_le_mul_of_nonneg_left ht hc.1,hc.2]

/-- Normalized parametric work: σ/F=z and w/(2G/F)=curve c z. -/
theorem curve_work (c : ℝ) :
    IntervalIntegrable (fun z => -2*z*deriv (curve c) z) volume 0 1 ∧
    (∫ z in (0 : ℝ)..1, -2*z*deriv (curve c) z) = 1 := by
  let P (z : ℝ) := z^2 - c/4*(z^2-6*z^4+5*z^6)
  have e : deriv (curve c) = fun z => -1+c/4*(1-12*z^2+15*z^4) :=
    funext fun z => (curve_derivative c z).deriv
  rw [e]
  have hi : IntervalIntegrable (fun z : ℝ => -2*z*(-1+c/4*(1-12*z^2+15*z^4))) volume 0 1 :=
    (show Continuous (fun z : ℝ => -2*z*(-1+c/4*(1-12*z^2+15*z^4))) by fun_prop)
      |>.intervalIntegrable _ _
  refine ⟨hi,?_⟩
  have hp (z : ℝ) : HasDerivAt P (-2*z*(-1+c/4*(1-12*z^2+15*z^4))) z := by
    have hh := (hasDerivAt_pow 2 z).sub ((((hasDerivAt_pow 2 z).sub
      ((hasDerivAt_pow 4 z).const_mul 6)).add ((hasDerivAt_pow 6 z).const_mul 5)).const_mul (c/4))
    apply hh.congr_deriv
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hp z) hi]
  norm_num [P]

/-- The two dimensionless pairs agree at both ends, not at half peak stress. -/
theorem equal_work_different_jump :
    curve 0 0 = curve (1 / 2) 0 ∧ curve 0 1 = curve (1 / 2) 1 ∧
    curve (1 / 2) (1 / 2) - curve 0 (1 / 2) = 3/256 := by
  norm_num [curve]

end LeanPF.Wu
