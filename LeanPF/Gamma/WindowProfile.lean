module

public import LeanPF.Gamma.Rotation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Elliptic profile attaining the confined two-trace bound

The interval has half-width R in scaled coordinates. B is half the total
angle of the rotated lift. The physical angular displacement subtracts
the linear rotation with slope k p.
-/

@[expose] public section
namespace LeanPF.Gamma.Window

open Real Set MeasureTheory

noncomputable def m (R B : ℝ) := cos B / cos R
noncomputable def c (R B : ℝ) := sin B / sin R
noncomputable def p (R B : ℝ) := m R B * c R B
noncomputable def X (R B t : ℝ) := m R B * cos t
noncomputable def Y (R B t : ℝ) := c R B * sin t
noncomputable def v (R B t : ℝ) := sqrt (X R B t ^ 2 + Y R B t ^ 2)
noncomputable def θ (R B t : ℝ) := arctan (Y R B t / X R B t)
noncomputable def u (R B k t : ℝ) := θ R B t - k * p R B * t

variable {R B k t : ℝ}

private theorem axes (hR : 0 < R) (hB : R < B) (hπ : B < π / 2) :
    0 < sin R ∧ 0 < cos R ∧ 0 < m R B ∧ m R B < 1 ∧ 1 < c R B := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hR (by linarith [pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (x := R) ⟨by linarith [pi_pos],hB.trans hπ⟩
  refine ⟨hs,hc,div_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hπ⟩) hc,
    (div_lt_one hc).mpr ?_,(one_lt_div hs).mpr ?_⟩
  · exact strictAntiOn_cos ⟨hR.le,by linarith [pi_pos]⟩
      ⟨(hR.trans hB).le,by linarith [pi_pos]⟩ hB
  exact strictMonoOn_sin ⟨by linarith [pi_pos],(hB.trans hπ).le⟩
    ⟨by linarith [pi_pos],hπ.le⟩ hB

theorem p_eq (R B : ℝ) : p R B = sin (2 * B) / sin (2 * R) := by
  rw [p,m,c,sin_two_mul,sin_two_mul,mul_div_mul_comm,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),mul_comm]

theorem X_pos (hR : 0 < R) (hB : R < B) (hπ : B < π / 2) (ht : t ∈ Icc (-R) R) :
    0 < X R B t :=
  mul_pos (axes hR hB hπ).2.2.1
    (cos_pos_of_mem_Ioo ⟨by linarith [ht.1],ht.2.trans_lt (hB.trans hπ)⟩)

theorem v_sq (R B t : ℝ) : v R B t ^ 2 = X R B t ^ 2 + Y R B t ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem v_endpoints (hR : 0 < R) (hB : R < B) (hπ : B < π / 2) :
    v R B (-R) = 1 ∧ v R B R = 1 := by
  obtain ⟨hs,hc,_⟩ := axes hR hB hπ
  have he : v R B R = 1 := by
    rw [v,X,Y,m,c,div_mul_cancel₀ _ hc.ne',div_mul_cancel₀ _ hs.ne',add_comm,
      sin_sq_add_cos_sq,Real.sqrt_one]
  refine ⟨?_, he⟩
  simpa [v,X,Y] using he

theorem v_range (hR : 0 < R) (hB : R < B) (hπ : B < π / 2) (ht : t ∈ Icc (-R) R) :
    v R B t ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨hs,_,hm,hm',hc⟩ := axes hR hB hπ
  have hpos : 0 < v R B t :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (X_pos hR hB hπ ht))
      (sq_nonneg _))
  have h₁ := Real.sin_le_sin_of_le_of_le_pi_div_two (x := t)
    (by linarith [ht.1]) (hB.trans hπ).le ht.2
  have h₂ := Real.sin_le_sin_of_le_of_le_pi_div_two (x := -R) (by linarith)
    (ht.2.trans_lt (hB.trans hπ)).le ht.1
  rw [sin_neg] at h₂
  have hsq : sin t ^ 2 ≤ sin R ^ 2 := by nlinarith
  have hm' : 0 ≤ c R B ^ 2 - m R B ^ 2 := by nlinarith
  have hform (x : ℝ) :
      v R B x ^ 2 = m R B ^ 2 + (c R B ^ 2 - m R B ^ 2) * sin x ^ 2 := by
    rw [v_sq,X,Y]
    linarith only [congrArg (fun z => m R B ^ 2 * z) (sin_sq_add_cos_sq x)]
  have hv := hform R
  rw [(v_endpoints hR hB hπ).2] at hv
  refine ⟨hpos,?_⟩
  nlinarith only [hv,hform t,mul_le_mul_of_nonneg_left hsq hm',sq_nonneg (v R B t - 1)]

theorem θ_eq (R B t : ℝ) :
    θ R B t = arctan (c R B / m R B * tan t) := by
  rw [θ,X,Y,tan_eq_sin_div_cos,div_mul_div_comm]

theorem θ_endpoints (hR : 0 < R) (hB : R < B) (hπ : B < π / 2) :
    θ R B (-R) = -B ∧ θ R B R = B := by
  obtain ⟨hs,hc,_⟩ := axes hR hB hπ
  have h : θ R B R = B := by
    rw [θ,X,Y,m,c,div_mul_cancel₀ _ hc.ne',div_mul_cancel₀ _ hs.ne',
      ← tan_eq_sin_div_cos,arctan_tan (by linarith [pi_pos]) hπ]
  refine ⟨?_,h⟩
  rw [θ_eq,tan_neg,mul_neg,arctan_neg,← θ_eq,h]

theorem polar (hR : 0 < R) (hB : R < B) (hπ : B < π / 2) (ht : t ∈ Icc (-R) R) :
    X R B t = v R B t * cos (θ R B t) ∧ Y R B t = v R B t * sin (θ R B t) := by
  have hx := X_pos hR hB hπ ht
  have hv := (v_range hR hB hπ ht).1
  have he : sqrt (1 + (Y R B t / X R B t) ^ 2) = v R B t / X R B t := by
    rw [← Real.sqrt_sq (div_pos hv hx).le]
    congr 1
    rw [div_pow,div_pow,v_sq]
    field_simp
  rw [θ,cos_arctan,sin_arctan,he]
  constructor <;> field_simp

private theorem dX (R B t : ℝ) : HasDerivAt (X R B) (m R B * -sin t) t :=
  (hasDerivAt_cos t).const_mul _
private theorem dY (R B t : ℝ) : HasDerivAt (Y R B) (c R B * cos t) t :=
  (hasDerivAt_sin t).const_mul _

theorem θ_derivative (hR : 0 < R) (hB : R < B) (hπ : B < π / 2) (ht : t ∈ Icc (-R) R) :
    HasDerivAt (θ R B) (p R B / v R B t ^ 2) t := by
  have hx := X_pos hR hB hπ ht
  apply (((dY R B t).div (dX R B t) hx.ne').arctan).congr_deriv
  have he : c R B * cos t * X R B t - Y R B t * (m R B * -sin t) = p R B := by
    unfold X Y p
    linarith only [congrArg (fun s => m R B * c R B * s) (sin_sq_add_cos_sq t)]
  rw [he,Pi.div_apply,v_sq]
  have h₀ := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg (Y R B t))
  have h₁ : 0 < 1 + (Y R B t / X R B t) ^ 2 := by positivity
  field_simp

noncomputable def action (R B t : ℝ) :=
  deriv (X R B) t ^ 2 + deriv (Y R B) t ^ 2 - X R B t ^ 2 - Y R B t ^ 2

theorem action_eq (R B t : ℝ) :
    action R B t = (c R B ^ 2 - m R B ^ 2) * (cos t ^ 2 - sin t ^ 2) := by
  rw [action,(dX R B t).deriv,(dY R B t).deriv,X,Y]
  ring

theorem action_integral (hR : 0 < R) (hB : R < B) (hπ : B < π / 2) :
    (∫ t in -R..R, action R B t) =
      2 * (cos (2 * R) - cos (2 * B)) / sin (2 * R) := by
  obtain ⟨hs,hc,_⟩ := axes hR hB hπ
  simp_rw [action_eq]
  rw [intervalIntegral.integral_const_mul,integral_cos_sq_sub_sin_sq,sin_neg,cos_neg,
    c,m,sin_two_mul,cos_two_mul_eq_one_sub,cos_two_mul_eq_one_sub]
  field_simp
  have h1 : cos R ^ 2 = 1 - sin R ^ 2 := by linarith [sin_sq_add_cos_sq R]
  have h2 : cos B ^ 2 = 1 - sin B ^ 2 := by linarith [sin_sq_add_cos_sq B]
  rw [h1,h2]
  ring

theorem v_derivative (hR : 0 < R) (hB : R < B) (hπ : B < π / 2) (ht : t ∈ Icc (-R) R) :
    HasDerivAt (v R B)
      ((X R B t * (m R B * -sin t) + Y R B t * (c R B * cos t)) / v R B t) t := by
  have hx := X_pos hR hB hπ ht
  have h₀ := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg (Y R B t))
  apply ((((dX R B t).pow 2).add ((dY R B t).pow 2)).sqrt h₀.ne').congr_deriv
  simp only [v,Pi.add_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  have hp := Real.sqrt_pos.mpr h₀
  field_simp

theorem u_derivative (hR : 0 < R) (hB : R < B) (hπ : B < π / 2) (ht : t ∈ Icc (-R) R)
    (k : ℝ) :
    HasDerivAt (u R B k) (p R B / v R B t ^ 2 - k * p R B) t := by
  simpa only [mul_one] using!
    (θ_derivative hR hB hπ ht).fun_sub ((hasDerivAt_id' t).const_mul (k * p R B))

theorem admissible (hR : 0 < R) (hB : R < B) (hπ : B < π / 2) (k : ℝ) :
    Admissible (-R) R (u R B k) (v R B) := by
  have hI : uIcc (-R) R = Icc (-R) R := uIcc_of_le (by linarith)
  have hx (t : ℝ) (ht : t ∈ uIcc (-R) R) := (X_pos hR hB hπ (hI ▸ ht)).ne'
  have hv (t : ℝ) (ht : t ∈ uIcc (-R) R) := (v_range hR hB hπ (hI ▸ ht)).1
  have hX : ContDiffOn ℝ 1 (X R B) (uIcc (-R) R) := by unfold X; fun_prop
  have hY : ContDiffOn ℝ 1 (Y R B) (uIcc (-R) R) := by unfold Y; fun_prop
  have hθ : ContDiffOn ℝ 1 (θ R B) (uIcc (-R) R) := (hY.div hX hx).arctan
  have hU : ContDiffOn ℝ 1 (u R B k) (uIcc (-R) R) := hθ.sub (by fun_prop)
  have hV : ContDiffOn ℝ 1 (v R B) (uIcc (-R) R) :=
    ((hX.pow 2).add (hY.pow 2)).sqrt (fun t ht =>
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hx t ht)) (sq_nonneg _)).ne')
  refine ⟨fun t ht => ⟨(v_range hR hB hπ ht).1.le,(v_range hR hB hπ ht).2⟩,
    hU.absolutelyContinuousOnInterval,hV.absolutelyContinuousOnInterval,?_,?_⟩
  · have hF : ContinuousOn (fun t => p R B / v R B t ^ 2 - k * p R B) (uIcc (-R) R) :=
      (continuousOn_const.div (hV.continuousOn.pow 2)
        (fun t ht => (sq_pos_of_pos (hv t ht)).ne')).sub continuousOn_const
    apply (hF.congr (fun t ht => (u_derivative hR hB hπ (hI ▸ ht) k).deriv)).pow 2
      |>.intervalIntegrable
  · have hF : ContinuousOn (fun t =>
        (X R B t * (m R B * -sin t) + Y R B t * (c R B * cos t)) / v R B t) (uIcc (-R) R) :=
      ContinuousOn.div (by unfold X Y; fun_prop) hV.continuousOn (fun t ht => (hv t ht).ne')
    apply (hF.congr (fun t ht => (v_derivative hR hB hπ (hI ▸ ht)).deriv)).pow 2
      |>.intervalIntegrable

private theorem speed (hR : 0 < R) (hB : R < B) (hπ : B < π / 2) (ht : t ∈ Icc (-R) R) :
    deriv (v R B) t ^ 2 + p R B ^ 2 / v R B t ^ 2 =
      deriv (X R B) t ^ 2 + deriv (Y R B) t ^ 2 := by
  have hp := (v_range hR hB hπ ht).1
  have he : p R B = X R B t * (c R B * cos t) - Y R B t * (m R B * -sin t) := by
    unfold X Y p
    linarith only [congrArg (fun s => m R B * c R B * s) (sin_sq_add_cos_sq t)]
  rw [(v_derivative hR hB hπ ht).deriv,(dX R B t).deriv,(dY R B t).deriv,he]
  field_simp
  rw [v_sq]
  ring

theorem density_eq (hR : 0 < R) (hB : R < B) (hπ : B < π / 2) (hk : 0 < k) (h1 : k < 1)
    (ht : t ∈ Icc (-R) R) :
    windowDensity k (u R B k) (v R B) t = 1 - k * p R B ^ 2 + action R B t := by
  obtain ⟨hp,hu⟩ := v_range hR hB hπ ht
  have hd : 0 < 1 - k * v R B t ^ 2 := by
    nlinarith [mul_nonneg hk.le (show 0 ≤ 1 - v R B t ^ 2 by nlinarith)]
  have h : v R B t ^ 2 / (1 - k * v R B t ^ 2) * deriv (u R B k) t ^ 2 =
      p R B ^ 2 / v R B t ^ 2 - k * p R B ^ 2 := by
    rw [(u_derivative hR hB hπ ht k).deriv]
    field_simp
  rw [windowDensity,h,action]
  linarith only [speed hR hB hπ ht,v_sq R B t]

/-- The unrotated displacement and integrity attain the full confined cost
for the angle difference prescribed by B. -/
theorem attains (hR : 0 < R) (hB : R < B) (hπ : B < π / 2) (hk : 0 < k) (h1 : k < 1) :
    Admissible (-R) R (u R B k) (v R B) ∧ v R B (-R) = 1 ∧ v R B R = 1 ∧
      u R B k R - u R B k (-R) = 2 * B - 2 * R * k * p R B ∧
      (∫ t in -R..R, windowDensity k (u R B k) (v R B) t) =
        2 * R * (1 - k * p R B ^ 2) + 2 * (cos (2 * R) - cos (2 * B)) / sin (2 * R) := by
  obtain ⟨hl,hr⟩ := v_endpoints hR hB hπ
  refine ⟨admissible hR hB hπ k,hl,hr,?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := θ_endpoints hR hB hπ
    rw [u,u,h₁,h₂]
    ring
  have hc : Continuous (action R B) := by
    rw [show action R B = _ from funext (action_eq R B)]
    fun_prop
  have he : (∫ t in -R..R, windowDensity k (u R B k) (v R B) t) =
      ∫ t in -R..R, (1 - k * p R B ^ 2) + action R B t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : -R ≤ R)]
    exact fun _ ht => density_eq hR hB hπ hk h1 ht
  rw [he,intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,action_integral hR hB hπ]
  ring

theorem u_strictMonoOn (hR : 0 < R) (hB : R < B) (hπ : B < π / 2) (h1 : k < 1) :
    StrictMonoOn (u R B k) (Icc (-R) R) := by
  have hc := (admissible hR hB hπ k).acU.continuousOn
  rw [uIcc_of_le (by linarith : -R ≤ R)] at hc
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc ?_
  intro t ht
  have ht' := interior_subset ht
  rw [(u_derivative hR hB hπ ht' k).deriv]
  obtain ⟨_,_,hm,_,hc'⟩ := axes hR hB hπ
  have hp : 0 < p R B := mul_pos hm (zero_lt_one.trans hc')
  obtain ⟨hv,hv'⟩ := v_range hR hB hπ ht'
  apply sub_pos.mpr
  apply lt_of_lt_of_le (show k * p R B < p R B by nlinarith)
  exact (le_div_iff₀ (sq_pos_of_pos hv)).mpr
    (mul_le_of_le_one_right hp.le (by nlinarith))

end LeanPF.Gamma.Window
