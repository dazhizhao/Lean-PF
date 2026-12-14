module

public import LeanPF.Gamma.CellBound

/-! Rotated lift for a confined damaged interval. Its phase is a linear combination
of displacement and position. The stiffness denominator stays strictly positive. -/

@[expose] public section
namespace LeanPF.Gamma
open Real Set Filter MeasureTheory
open scoped Topology ENNReal

variable {a d k : ℝ} {u v : ℝ → ℝ}

/-- Here u denotes the displacement in angular units, i.e. π times the
opening normalized by 2G/f. k=1-b/A. Energy is multiplied by π/G. -/
noncomputable def windowDensity (k : ℝ) (u v : ℝ → ℝ) (t : ℝ) :=
  1 - v t ^ 2 + deriv v t ^ 2 + v t ^ 2 / (1 - k*v t^2) * deriv u t ^ 2

noncomputable def angleX (u v : ℝ → ℝ) (q t : ℝ) := v t * cos (u t + q*t)
noncomputable def angleY (u v : ℝ → ℝ) (q t : ℝ) := v t * sin (u t + q*t)

theorem rotation_square (hk : 0 < k) (hu : k < 1) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (e q : ℝ) :
    v^2/(1-k*v^2)*e^2 + q^2/k - v^2*(e+q)^2 =
      (k*v^2*e-q*(1-k*v^2))^2/(k*(1-k*v^2)) := by
  have h : 0 < 1-k*v^2 := by
    nlinarith [mul_nonneg hk.le (show 0 ≤ 1-v^2 by nlinarith [hv.1,hv.2])]
  generalize heq : 1-k*v^2 = D at h ⊢
  field_simp
  rw [← heq]
  ring

theorem window_integrable (h : Admissible a d u v) (hd : a < d) (hk : 0 < k) (hu : k < 1) :
    IntervalIntegrable (windowDensity k u v) volume a d := by
  have hc := h.acV.continuousOn
  have hf : ContinuousOn (fun t => v t^2/(1-k*v t^2)) (uIcc a d) := by
    apply (hc.pow 2).div (by fun_prop)
    rw [uIcc_of_le hd.le]
    intro t ht
    have hv := h.range t ht
    exact ne_of_gt (show 0 < 1-k*v t^2 by
      nlinarith [mul_nonneg hk.le (show 0 ≤ 1-v t^2 by nlinarith [hv.1,hv.2])])
  have h1 : ContinuousOn (fun t => 1 - v t^2) (uIcc a d) := continuousOn_const.sub (hc.pow 2)
  exact (h1.intervalIntegrable.add h.sqV).add (h.sqU.continuousOn_mul hf)

private theorem deriv_rotate {t : ℝ} (q : ℝ) (hu : DifferentiableAt ℝ u t)
    (hv : DifferentiableAt ℝ v t) :
    deriv (angleX u v q) t ^ 2 + deriv (angleY u v q) t ^ 2 =
      deriv v t ^ 2 + v t ^ 2 * (deriv u t + q)^2 := by
  have hd := hu.hasDerivAt.fun_add ((hasDerivAt_id' t).const_mul q)
  have dx := hv.hasDerivAt.fun_mul hd.cos
  have dy := hv.hasDerivAt.fun_mul hd.sin
  unfold angleX angleY
  rw [dx.deriv,dy.deriv]
  linear_combination (deriv v t ^ 2 + v t ^ 2 * (deriv u t + q)^2) *
    Real.sin_sq_add_cos_sq (u t + q*t)

theorem rotation (h : Admissible a d u v) (hd : a < d) (hk : 0 < k) (h1 : k < 1)
    (q : ℝ) :
    let X := angleX u v q
    let Y := angleY u v q
    AbsolutelyContinuousOnInterval X a d ∧ AbsolutelyContinuousOnInterval Y a d ∧
    IntervalIntegrable (fun t => deriv X t ^ 2) volume a d ∧
    IntervalIntegrable (fun t => deriv Y t ^ 2) volume a d ∧
    (∫ t in a..d, deriv X t ^ 2-X t ^ 2) + (∫ t in a..d, deriv Y t ^ 2-Y t ^ 2) ≤
      (∫ t in a..d, windowDensity k u v t) + (d-a)*(q^2/k-1) := by
  let X := angleX u v q
  let Y := angleY u v q
  have hi : AbsolutelyContinuousOnInterval (fun t : ℝ => q*t) a d :=
    (show ContDiff ℝ 1 (fun t : ℝ => q*t) by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have hx : AbsolutelyContinuousOnInterval X a d :=
    h.acV.mul (Real.lipschitzWith_cos.comp_absolutelyContinuousOnInterval (h.acU.add hi))
  have hy : AbsolutelyContinuousOnInterval Y a d :=
    h.acV.mul (Real.lipschitzWith_sin.comp_absolutelyContinuousOnInterval (h.acU.add hi))
  have hs := window_integrable h hd hk h1
  have hg := hs.add (intervalIntegrable_const (c := q^2/k))
  have he : ∀ᵐ t, t ∈ uIcc a d →
      deriv X t^2 + deriv Y t^2 ≤ windowDensity k u v t + q^2/k - (1-v t^2) := by
    filter_upwards [h.acU.ae_differentiableAt,h.acV.ae_differentiableAt] with t ht ht' ht0
    have hr := h.range t (by rwa [uIcc_of_le hd.le] at ht0)
    have ht1 : 0 < 1 - k*v t^2 := by
      nlinarith [mul_nonneg hk.le (show 0 ≤ 1-v t^2 by nlinarith [hr.1,hr.2])]
    have sq := rotation_square hk h1 hr (deriv u t) q
    have hz : 0 ≤ v t^2/(1-k*v t^2)*deriv u t^2 + q^2/k - v t^2*(deriv u t+q)^2 := by
      rw [sq]; positivity
    unfold X Y windowDensity
    rw [deriv_rotate q (ht ht0) (ht' ht0)]
    linarith
  have bound (f : ℝ → ℝ) (hf : AbsolutelyContinuousOnInterval f a d)
      (hle : ∀ t, deriv f t^2 ≤ deriv X t^2 + deriv Y t^2) :
      IntervalIntegrable (fun t => deriv f t ^ 2) volume a d := by
    refine hg.mono_fun (hf.intervalIntegrable_deriv.def'.aestronglyMeasurable.pow 2) ?_
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_uIoc] with t ht ht0
    have hm := uIoc_subset_uIcc ht0
    have hr := h.range t (by rw [uIcc_of_le hd.le] at hm; exact hm)
    simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (deriv f t))]
    apply le_trans _ (le_abs_self _)
    nlinarith [hle t,ht hm,hr.1,hr.2]
  have ix := bound X hx (fun t => le_add_of_nonneg_right (sq_nonneg _))
  have iy := bound Y hy (fun t => le_add_of_nonneg_left (sq_nonneg _))
  have jx := ix.sub ((hx.continuousOn.pow 2).intervalIntegrable)
  have jy := iy.sub ((hy.continuousOn.pow 2).intervalIntegrable)
  simp only [Pi.pow_apply] at jx jy
  refine ⟨hx,hy,ix,iy,?_⟩
  change (∫ t in a..d, deriv X t ^ 2-X t ^ 2) + (∫ t in a..d, deriv Y t ^ 2-Y t ^ 2) ≤ _
  rw [← intervalIntegral.integral_add jx jy, ← smul_eq_mul, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_add hs intervalIntegrable_const]
  apply intervalIntegral.integral_mono_ae_restrict hd.le (jx.add jy)
    (hs.add intervalIntegrable_const)
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_Icc] with t ht hm
  have ht1 : X t^2 + Y t^2 = v t^2 := by
    unfold X Y angleX angleY
    linear_combination v t^2 * Real.sin_sq_add_cos_sq (u t+q*t)
  linarith [ht (by rw [uIcc_of_le hd.le]; exact hm)]

end LeanPF.Gamma
