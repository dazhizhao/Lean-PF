module

public import LeanPF.Gamma.Rotation
public import LeanPF.Gamma.Jacobi

/-! Dual bound on a confined band of length T in phase-field units.
q is free. No symmetry, monotonicity or positive lower bound on integrity
is required. The displacement is in angular units. -/

@[expose] public section
namespace LeanPF.Gamma
open Real Set MeasureTheory Filter
open scoped Topology

variable {a d k : ℝ} {u v : ℝ → ℝ}

theorem window_bound (h : Admissible a d u v) (ha : a < d) (hd : d - a < π)
    (hk : 0 < k) (h1 : k < 1) (hl : v a = 1) (hr : v d = 1) (q : ℝ) :
    (d-a)*(1-q^2/k) + 2*(cos (d-a) - cos (u d - u a + (d-a)*q))/sin (d-a) ≤
      ∫ t in a..d, windowDensity k u v t := by
  obtain ⟨hx,hy,hix,hiy,hrot⟩ := rotation h ha hk h1 q
  let X := angleX u v q
  let Y := angleY u v q
  have h := (add_le_add (jacobi ha hd hx hix) (jacobi ha hd hy hiy)).trans hrot
  have p (t) (ht : v t = 1) : X t ^ 2 + Y t ^ 2 = 1 := by
    simp only [X,Y,angleX,angleY,ht,one_mul]
    linarith [sin_sq_add_cos_sq (u t+q*t)]
  have e : X a*X d + Y a*Y d = cos (u d - u a + (d-a)*q) := by
    simp only [X,Y,angleX,angleY,hl,hr,one_mul]
    rw [show u d - u a + (d-a)*q = (u d+q*d)-(u a+q*a) by ring,cos_sub]
    ring
  have he : ((X a^2+X d^2)*cos (d-a)-2*X a*X d)/sin (d-a) +
      ((Y a^2+Y d^2)*cos (d-a)-2*Y a*Y d)/sin (d-a) =
      2*(cos (d-a) - cos (u d-u a+(d-a)*q))/sin (d-a) := by
    rw [← add_div]
    congr 1
    linear_combination cos (d-a) * p a hl + cos (d-a) * p d hr - 2 * e
  change ((X a^2+X d^2)*cos (d-a)-2*X a*X d)/sin (d-a) +
      ((Y a^2+Y d^2)*cos (d-a)-2*Y a*Y d)/sin (d-a) ≤ _ at h
  rw [he] at h
  linarith

/-- The stress parameter maximizing the bound along the internal branch. -/
theorem window_candidate (h : Admissible a d u v) (ha : a < d) (hd : d - a < π)
    (hk : 0 < k) (h1 : k < 1) (hl : v a = 1) (hr : v d = 1)
    {β p : ℝ} (hu : u d - u a = β - (d - a) * (k * p)) :
    (d-a)*(1-k*p^2) + 2*(cos (d-a)-cos β)/sin (d-a) ≤
      ∫ t in a..d, windowDensity k u v t := by
  have hw := window_bound h ha hd hk h1 hl hr (k*p)
  rw [hu,sub_add_cancel,show (k*p)^2/k=k*p^2 by field_simp] at hw
  exact hw

/-- Limit lower bound for arbitrary sequences confined to the same scaled interval. -/
theorem window_liminf {k : ℕ → ℝ} {u v : ℕ → ℝ → ℝ} {s : ℝ}
    (ha : a < d) (hd : d - a < π) (h : ∀ n, Admissible a d (u n) (v n))
    (hk : ∀ n, k n ∈ Ioo (0 : ℝ) 1) (ht : Tendsto k atTop (𝓝 1))
    (hl : ∀ n, v n a = 1) (hr : ∀ n, v n d = 1)
    (hu : Tendsto (fun n => u n d - u n a) atTop (𝓝 s)) (q : ℝ) :
    ENNReal.ofReal ((d-a)*(1-q^2) + 2*(cos (d-a)-cos (s+(d-a)*q))/sin (d-a)) ≤
      liminf (fun n => ENNReal.ofReal (∫ t in a..d, windowDensity (k n) (u n) (v n) t)) atTop := by
  have hs := (((tendsto_const_nhds (x := q^2)).div ht one_ne_zero).const_sub 1).const_mul (d-a)
  have hcos := (continuous_cos.tendsto _).comp (hu.add_const ((d-a)*q))
  have he := hs.add (((hcos.const_sub
    (cos (d-a))).const_mul 2).div_const (sin (d-a)))
  rw [div_one] at he
  refine (le_liminf_iff).2 fun r hr' => ?_
  filter_upwards [(ENNReal.tendsto_ofReal he).eventually (lt_mem_nhds hr')] with n hn
  exact hn.trans_le (ENNReal.ofReal_le_ofReal
    (window_bound (h n) ha hd (hk n).1 (hk n).2 (hl n) (hr n) q))

/-- Rescaling the displacement alone costs no more, a useful extension above saturation. -/
theorem window_shrink (h : Admissible a d u v) (ha : a < d) (hk : 0 < k) (h1 : k < 1)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Admissible a d (fun t => r*u t) v ∧
    (∫ t in a..d, windowDensity k (fun x => r*u x) v t) ≤
    ∫ t in a..d, windowDensity k u v t := by
  have he : ∀ᵐ t, t ∈ uIcc a d → deriv (fun x => r*u x) t = r * deriv u t := by
    filter_upwards [h.acU.ae_differentiableAt] with t ht ht'
    exact ((ht ht').hasDerivAt.const_mul r).deriv
  have hu' : IntervalIntegrable (fun t => deriv (fun x => r*u x) t ^ 2) volume a d := by
    apply (h.sqU.const_mul (r^2)).congr_ae
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_uIoc] with t ht ht'
    rw [ht (uIoc_subset_uIcc ht'),mul_pow]
  have hu : Admissible a d (fun t => r*u t) v :=
    ⟨h.range,h.acU.const_mul r,h.acV,hu',h.sqV⟩
  refine ⟨hu,intervalIntegral.integral_mono_ae_restrict ha.le
    (window_integrable hu ha hk h1) (window_integrable h ha hk h1) ?_⟩
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_Icc] with t ht ht'
  have hv := h.range t ht'
  have hd : 0 < 1-k*v t^2 := by
    nlinarith [mul_nonneg hk.le (show 0 ≤ 1-v t^2 by nlinarith [hv.1,hv.2])]
  unfold windowDensity
  rw [ht (by rwa [uIcc_of_le ha.le]), mul_pow]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hr.1,hr.2])) (by positivity)) _

theorem window_saturated {k : ℕ → ℝ} {u v : ℕ → ℝ → ℝ} {s : ℝ}
    (ha : a < d) (hd : d - a < π) (h : ∀ n, Admissible a d (u n) (v n))
    (hk : ∀ n, k n ∈ Ioo (0 : ℝ) 1) (ht : Tendsto k atTop (𝓝 1))
    (hl : ∀ n, v n a = 1) (hr : ∀ n, v n d = 1)
    (hu : Tendsto (fun n => u n d - u n a) atTop (𝓝 s)) (hs : π ≤ s) :
    ENNReal.ofReal (d-a + 2*(cos (d-a)+1)/sin (d-a)) ≤
      liminf (fun n => ENNReal.ofReal (∫ t in a..d, windowDensity (k n) (u n) (v n) t)) atTop := by
  have hp := pi_pos.trans_le hs
  have hh := fun n => window_shrink (h n) ha (hk n).1 (hk n).2
    (show π/s ∈ Icc (0:ℝ) 1 from ⟨by positivity,(div_le_one hp).mpr hs⟩)
  have hi := hu.const_mul (π/s)
  rw [div_mul_cancel₀ _ hp.ne'] at hi
  simp only [mul_sub] at hi
  have hb := window_liminf ha hd (fun n => (hh n).1) hk ht hl hr hi 0
  simp only [zero_pow (by decide : 2 ≠ 0),sub_zero,mul_one,mul_zero,add_zero,cos_pi,
    sub_neg_eq_add] at hb
  exact hb.trans (liminf_le_liminf (.of_forall fun n => ENNReal.ofReal_le_ofReal (hh n).2))

end LeanPF.Gamma
