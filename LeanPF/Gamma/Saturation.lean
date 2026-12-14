module

public import LeanPF.Gamma.Glue
public import LeanPF.Gamma.Cell

/-!
# Saturation by a fully separated core

Two half-sine transitions cost G in total. A short interval of zero integrity
accommodates the entire displacement difference. Its cost tends to zero.
All witnesses are admissible functions for fixed positive phase-field length.
-/

@[expose] public section
namespace LeanPF.Gamma
open Real Set MeasureTheory

variable {E G b A a d U V : ℝ}

private theorem smooth_pair {u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (h : ∀ x ∈ Icc a d, v x ∈ Icc (0 : ℝ) 1) : Admissible a d u v :=
  ⟨h,hu.contDiffOn.absolutelyContinuousOnInterval,hv.contDiffOn.absolutelyContinuousOnInterval,
    ((hu.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _,
    ((hv.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _⟩

private theorem wave {r : ℝ → ℝ} {σ : ℝ}
    (hb : 0 < b) (hA : 0 < A) (had : a < d)
    (hr : ContDiff ℝ 1 r) (hr' : ∀ x, HasDerivAt r (σ / b) x) (hσ : σ ^ 2 = 1)
    (hrg : ∀ x ∈ Icc a d, r x ∈ Icc (0 : ℝ) (π / 2))
    (he : σ * ((r d + sin (r d) * cos (r d)) - (r a + sin (r a) * cos (r a))) = π / 2) :
    Segment E G b A a d U U (sin (r a)) (sin (r d)) (G / 2) := by
  let v (t : ℝ) := sin (r t)
  have hv : ContDiff ℝ 1 v := hr.sin
  have h : Admissible a d (fun _ => U) v := smooth_pair contDiff_const hv (by
    intro x hx
    exact ⟨sin_nonneg_of_nonneg_of_le_pi (hrg x hx).1
      (by linarith [(hrg x hx).2,Real.pi_pos]), sin_le_one _⟩)
  refine ⟨_,_,h,rfl,rfl,rfl,rfl,fun _ _ => left_mem_uIcc,?_⟩
  let P (x : ℝ) := G / π * σ * (r x + sin (r x) * cos (r x))
  have hP (x : ℝ) : HasDerivAt P (density E G b A (fun _ => U) v x) x := by
    have h' := hr' x
    apply ((h'.add (h'.sin.mul h'.cos)).const_mul (G / π * σ)).congr_deriv
    unfold density v
    rw [deriv_const,h'.sin.deriv,mul_pow,div_pow,hσ]
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
    have hπ := Real.pi_pos
    field_simp
    rw [hσ]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hP x)
    (h.integrable had hb hA E G)]
  unfold P
  rw [← mul_sub, mul_assoc (G / π),he]
  have hp := Real.pi_pos
  exact le_of_eq (by field_simp)

theorem half_waves (hb : 0 < b) (hA : 0 < A) (hlen : d - a = π / 2 * b) :
    Segment E G b A a d U U 1 0 (G / 2) ∧ Segment E G b A a d U U 0 1 (G / 2) := by
  have had : a < d := sub_pos.mp (hlen.trans_gt (mul_pos Real.pi_div_two_pos hb))
  have he : (d - a) / b = π / 2 := (div_eq_iff hb.ne').mpr hlen
  constructor
  · have h := wave (a := a) (d := d) (E := E) (G := G) (U := U)
      (r := fun x => (d - x) / b) (σ := -1) hb hA had (by fun_prop)
      (fun x => ((hasDerivAt_id' x).const_sub d).div_const b) (by norm_num)
      (by
        intro x hx
        exact ⟨div_nonneg (sub_nonneg.mpr hx.2) hb.le, (div_le_iff₀ hb).mpr
          (by linarith [hx.1])⟩)
      (by rw [he]; simp)
    simpa [he] using h
  · have h := wave (a := a) (d := d) (E := E) (G := G) (U := U)
      (r := fun x => (x - a) / b) (σ := 1) hb hA had (by fun_prop)
      (fun x => ((hasDerivAt_id' x).sub_const a).div_const b) (by norm_num)
      (by
        intro x hx
        exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hb.le, (div_le_iff₀ hb).mpr
          (by linarith [hx.2])⟩)
      (by rw [he]; simp)
    simpa [he] using h

theorem broken_core (had : a < d) :
    Segment E G b A a d U V 0 0 ((d - a) * (G / π * (1 / b))) := by
  let u (t : ℝ) := U + (V - U) * ((t - a) / (d - a))
  have h : Admissible a d u (fun _ => 0) := smooth_pair (by unfold u; fun_prop)
    contDiff_const (by simp)
  refine ⟨_,_,h,by simp [u],by simp [u,(sub_pos.mpr had).ne'],rfl,rfl,?_,?_⟩
  · intro x hx
    have ht := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr had).le
    have ht' := (div_le_one (sub_pos.mpr had)).mpr (by linarith [hx.2] : x - a ≤ d - a)
    rw [← segment_eq_uIcc]
    refine ⟨1 - (x - a) / (d - a),(x - a) / (d - a),sub_nonneg.mpr ht',ht,
      by ring,?_⟩
    unfold u
    simp only [smul_eq_mul]
    ring
  · exact le_of_eq (by simp [density, intervalIntegral.integral_const, smul_eq_mul]; ring)

private theorem intact_tail :
    Segment E G b A a d U U 1 1 0 := by
  have h : Admissible a d (fun _ => U) (fun _ => 1) :=
    smooth_pair contDiff_const contDiff_const (by simp)
  exact ⟨_,_,h,rfl,rfl,rfl,rfl,fun _ _ => left_mem_uIcc,by simp [density]⟩

/-- The plateau can be chosen arbitrarily short at fixed b. The free tail
absorbs the remaining length. No regularity or sign condition on the end
displacements is required. -/
theorem cell_fractured {η : ℝ} (hG : 0 < G) (hb : 0 < b) (hA : 0 < A)
    (fit : π * b < d - a) (hη : 0 < η) :
    Segment E G b A a d U V 1 1 (G + η) := by
  let k := G / π * (1 / b)
  have hk : 0 < k := mul_pos (div_pos hG Real.pi_pos) (by positivity)
  obtain ⟨δ,hδ,hδ'⟩ := exists_between
    (lt_min (sub_pos.mpr fit) (div_pos hη hk))
  let x := a + π / 2 * b
  let y := x + δ
  let z := y + π / 2 * b
  have hw := mul_pos Real.pi_div_two_pos hb
  have hax : a < x := by unfold x; linarith
  have hxy : x < y := by unfold y; linarith
  have hyz : y < z := by unfold z; linarith
  have hzd : z < d := by unfold z y x; linarith [(lt_min_iff.mp hδ').1]
  have h1 : Segment E G b A a x U U 1 0 (G / 2) :=
    (half_waves hb hA (by unfold x; ring : x - a = π / 2 * b)).1
  have h2 : Segment E G b A x y U V 0 0 ((y - x) * k) := broken_core hxy
  have h3 : Segment E G b A y z V V 0 1 (G / 2) :=
    (half_waves hb hA (by unfold z; ring : z - y = π / 2 * b)).2
  have h4 : Segment E G b A z d V V 1 1 0 := intact_tail
  have h12 := h1.join h2 hb hA hax hxy left_mem_uIcc
  have h34 := h3.join h4 hb hA hyz hzd left_mem_uIcc
  have h := h12.join h34 hb hA (hax.trans hxy) (hyz.trans hzd) right_mem_uIcc
  obtain ⟨u,v,had,hu,hv,ha,hd,hr,he⟩ := h
  refine ⟨u,v,had,hu,hv,ha,hd,hr,he.trans ?_⟩
  have hsmall := (lt_div_iff₀ hk).mp (lt_min_iff.mp hδ').2
  rw [show y - x = δ by unfold y; ring]
  linarith

theorem cell_saturated {l s η : ℝ} (hG : 0 < G) (hb : 0 < b) (hA : 0 < A)
    (fit : π * b < d - a) (hc : cost l s = 1) (hη : 0 < η) :
    Segment E G b A a d U V 1 1 (G * cost l s + η) := by
  rw [hc,mul_one]
  exact cell_fractured hG hb hA fit hη

end LeanPF.Gamma
