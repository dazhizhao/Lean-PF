module

public import LeanPF.Gamma.Rotation
public import LeanPF.Gamma.Saturation

/-!
# Fully separated competitors in a narrow window

A centered damaged plateau carries the displacement at zero elastic cost.
Two sine arcs of length r recover the saturated value as r increases to R.
-/

@[expose] public section
namespace LeanPF.Gamma

open Real Set Filter MeasureTheory
open scoped Topology

variable {R r k a d U : ℝ}

private theorem arc {E A σ : ℝ} {φ : ℝ → ℝ} (ha : a < d) (hA : 0 < A)
    (hr : 0 < r) (hπ : r < π / 2) (hφ : ContDiff ℝ 1 φ)
    (hφ' : ∀ t, HasDerivAt φ σ t) (hσ : σ ^ 2 = 1)
    (hφr : ∀ t ∈ Icc a d, φ t ∈ Icc (0 : ℝ) r)
    (he : σ * (sin (φ d) * cos (φ d) - sin (φ a) * cos (φ a)) = sin r * cos r) :
    Segment E π 1 A a d U U (sin (φ a) / sin r) (sin (φ d) / sin r)
      ((d - a) + cos r / sin r) := by
  let v (x : ℝ) := sin (φ x) / sin r
  have hs := Real.sin_pos_of_pos_of_lt_pi hr (by linarith [pi_pos])
  have hv : ContDiff ℝ 1 v := hφ.sin.div_const _
  have hu : ContDiff ℝ 1 (fun _ : ℝ => U) := contDiff_const
  have h : Admissible a d (fun _ => U) v := by
    refine ⟨?_,hu.contDiffOn.absolutelyContinuousOnInterval,
      hv.contDiffOn.absolutelyContinuousOnInterval,
      ((hu.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _,
      ((hv.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _⟩
    intro x hx
    have ht := hφr x hx
    exact ⟨div_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1
      (by linarith [ht.2,pi_pos])) hs.le, (div_le_one hs).mpr
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1,pi_pos]) hπ.le ht.2)⟩
  refine ⟨_,_,h,rfl,rfl,rfl,rfl,fun _ _ => left_mem_uIcc,?_⟩
  let P (t : ℝ) := t + σ * (sin (φ t) * cos (φ t)) / sin r ^ 2
  have hd (t : ℝ) : HasDerivAt P (density E π 1 A (fun _ => U) v t) t := by
    have hs' := (hφ' t).sin
    apply ((hasDerivAt_id' t).add
      (((hs'.mul (hφ' t).cos).const_mul σ).div_const (sin r ^ 2))).congr_deriv
    unfold density v
    rw [deriv_const,(hs'.div_const (sin r)).deriv,div_self pi_ne_zero]
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,one_mul,div_one]
    field_simp
    linarith only [congrArg (fun x => x * sin (φ t) ^ 2) hσ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (h.integrable ha zero_lt_one hA E π)]
  apply le_of_eq
  unfold P
  field_simp
  linarith only [he]

private theorem arc_pair {E A : ℝ} (hA : 0 < A) (hr : 0 < r) (hπ : r < π / 2)
    (h : d - a = r) :
    Segment E π 1 A a d U U 1 0 (r + cos r / sin r) ∧
      Segment E π 1 A a d U U 0 1 (r + cos r / sin r) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hr (by linarith [pi_pos])
  have ha := sub_pos.mp (h.trans_gt hr)
  constructor
  · have he := arc (E := E) (U := U) (σ := -1) (φ := fun t => d - t)
      ha hA hr hπ (by fun_prop) (fun t => (hasDerivAt_id' t).const_sub d) (by norm_num)
      (by intro t ht; exact ⟨sub_nonneg.mpr ht.2,by linarith [ht.1]⟩)
      (by simp [h])
    simpa [h,hs.ne'] using he
  · have he := arc (E := E) (U := U) (σ := 1) (φ := fun t => t - a)
      ha hA hr hπ (by fun_prop) (fun t => (hasDerivAt_id' t).sub_const a) (by norm_num)
      (by intro t ht; exact ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩)
      (by simp [h])
    simpa [h,hs.ne'] using he

/-- The angular functional is an instance of the physical functional.
This identity permits use of the existing exact gluing operation. -/
theorem window_normalization {u v : ℝ → ℝ} {t : ℝ} (h1 : k < 1)
    (hv : v t ∈ Icc (0 : ℝ) 1) :
    windowDensity k u v t = density (2 / (1 - k)) π 1 (1 / (1 - k)) u v t := by
  have h := sub_pos.mpr h1
  have h' := denominator zero_lt_one (one_div_pos.mpr h) hv
  rw [div_one] at h'
  have he : 1 - k * v t ^ 2 = (1 - k) * (v t ^ 2 + 1 / (1 - k) * (1 - v t ^ 2)) := by
    field_simp
    ring
  rw [windowDensity,density,div_self pi_ne_zero,one_mul,one_mul,div_one,div_one,he,add_comm]
  congr 1
  field_simp

theorem window_break_value (hR : 0 < R) (hπ : R < π / 2) :
    2 * (cos (2 * R) + 1) / sin (2 * R) = 2 * (cos R / sin R) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hR (by linarith [pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (x := R) ⟨by linarith [pi_pos],hπ⟩
  rw [cos_two_mul,sin_two_mul]
  field_simp
  ring

theorem window_break {η : ℝ} (hR : 0 < R) (hπ : R < π / 2) (_hk : 0 < k) (h1 : k < 1)
    (s : ℝ) (hη : 0 < η) :
    ∃ u v, Admissible (-R) R u v ∧ v (-R) = 1 ∧ v R = 1 ∧ u R - u (-R) = s ∧
      (∫ t in -R..R, windowDensity k u v t) ≤ 2 * R + 2 * (cos (2 * R) + 1) / sin (2 * R) + η := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hR (by linarith [pi_pos])
  have hf : ContinuousAt (fun x => 2 * (cos x / sin x)) R :=
    continuousAt_const.mul (continuous_cos.continuousAt.div continuous_sin.continuousAt hs.ne')
  have hlim := hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio R))
  obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r in 𝓝[<] R, r ∈ Ioo (0 : ℝ) R from
    Ioo_mem_nhdsLT hR).and (hlim.eventually (gt_mem_nhds
      (lt_add_of_pos_right (2 * (cos R / sin R)) hη)))).exists
  let x := -R + r
  let y := R - r
  have hx : -R < x := by unfold x; linarith [hr.1]
  have hxy : x < y := by unfold x y; linarith [hr.2]
  have hy : y < R := by unfold y; linarith [hr.1]
  have hA := one_div_pos.mpr (sub_pos.mpr h1)
  let E := 2 / (1 - k)
  let A := 1 / (1 - k)
  have hL : Segment E π 1 A (-R) x 0 0 1 0 (r + cos r / sin r) :=
    (arc_pair hA hr.1 (hr.2.trans hπ) (by unfold x; ring : x - -R = r)).1
  have hM : Segment E π 1 A x y 0 s 0 0 (y - x) := by
    simpa [pi_ne_zero] using (broken_core (E := E) (G := π) (b := 1) (A := A)
      (U := 0) (V := s) hxy)
  have hR' : Segment E π 1 A y R s s 0 1 (r + cos r / sin r) :=
    (arc_pair hA hr.1 (hr.2.trans hπ) (by unfold y; ring : R - y = r)).2
  have h := (hL.join hM zero_lt_one hA hx hxy left_mem_uIcc).join hR' zero_lt_one hA
    (hx.trans hxy) hy right_mem_uIcc
  obtain ⟨u,v,hu,h₀,h₁,h₂,h₃,_,he⟩ := h
  refine ⟨u,v,hu,h₂,h₃,by rw [h₀,h₁,sub_zero],?_⟩
  have hi : (∫ t in -R..R, windowDensity k u v t) = ∫ t in -R..R, density E π 1 A u v t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : -R ≤ R)]
    exact fun t ht => window_normalization h1 (hu.range t ht)
  rw [hi,window_break_value hR hπ]
  apply he.trans
  unfold x y
  linarith only [hr']

end LeanPF.Gamma
