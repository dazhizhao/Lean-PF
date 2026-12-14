module

public import LeanPF.Wu2018.Harmonics

/-! A two-sided bound for the error of the fixed-grid derivative.
Three vanishing trigonometric moments isolate the coefficient 1/8. -/

@[expose] public section
namespace LeanPF.Wu
open Real Set Filter
open scoped Topology

variable {N i : ℕ} {z : ℝ}

private theorem vertex_est (hz : 0 < z) (hl : z ≤ 1) (hn : 0 < N) (hi : i ≤ N) :
    let a := (z * invY z (node N i))^2
    let b := cos (angle N z i)^2
    a ≤ 1 ∧ b ≤ a ∧ a ≤ b + z^2 := by
  have h := polar_coordinates hz (grid_point hn hi)
  have he : (z * invY z (node N i))^2 =
      cos (angle N z i)^2 + z^2 * sin (angle N z i)^2 := by
    unfold angle
    rw [h.2.2,h.2.1]
    linear_combination -(z * invY z (node N i))^2 * sin_sq_add_cos_sq (node N i)
  rw [he]
  have l : z^2 ≤ 1 := by nlinarith
  refine ⟨?_, le_add_of_nonneg_right (by positivity), ?_⟩
  · linarith [mul_le_mul_of_nonneg_right l (sq_nonneg (sin (angle N z i))),
      sin_sq_add_cos_sq (angle N z i)]
  · linarith [mul_le_mul_of_nonneg_left (sin_sq_le_one (angle N z i)) (sq_nonneg z)]

theorem angular_bounds (hz : 0 < z) (hl : z ≤ 1) (hi : i < N) :
    let c := midCos N z i
    let C := cos (stepAngle N z i)
    let A := (z * mass N z i)^2
    0 ≤ C ∧ C ≤ 1 ∧ A ≤ 1 ∧ 1-C^2 = ratioSq N z * A ∧
      |A - ((1+c)/2)^2| ≤ 2*z^2 + ratioSq N z := by
  have hn := (Nat.zero_le i).trans_lt hi
  have hi₁ := vertex_est hz hl hn hi.le
  have hi₂ := vertex_est hz hl hn hi
  let a := angle N z i
  let b := angle N z (i+1)
  let A := (z * mass N z i)^2
  let C := cos (stepAngle N z i)
  let c := midCos N z i
  have hA : A = (z * invY z (node N i))^2 * (z * invY z (node N (i+1)))^2 := by
    unfold A
    rw [mass_eq]
    ring
  have h1 : A ≤ 1 := by
    rw [hA]
    exact (mul_le_of_le_one_left (sq_nonneg _) hi₁.1).trans hi₂.1
  have h2 : (cos b * cos a)^2 ≤ A := by
    rw [hA,mul_comm (cos b),mul_pow]
    exact mul_le_mul hi₁.2.1 hi₂.2.1 (sq_nonneg _) (sq_nonneg _)
  have h3 : A ≤ (cos b * cos a)^2 + 2*z^2 := by
    rw [hA,mul_pow]
    have k := mul_le_mul_of_nonneg_right hi₁.2.2 (sq_nonneg (z * invY z (node N (i+1))))
    have l := mul_le_mul_of_nonneg_left hi₂.2.2 (sq_nonneg (cos a))
    unfold a b at *
    linarith [mul_le_mul_of_nonneg_left hi₂.1 (sq_nonneg z),
      mul_le_mul_of_nonneg_left (cos_sq_le_one (angle N z i)) (sq_nonneg z)]
  have h4 : 1-C^2 = ratioSq N z * A := by
    have hs : sin (stepAngle N z i) = sin (mesh N)*mass N z i := (sine_increment hz hi).2
    rw [show 1-C^2 = sin (stepAngle N z i)^2 by
      unfold C; linarith [sin_sq_add_cos_sq (stepAngle N z i)],hs]
    unfold A ratioSq
    field_simp
  have h5 : C = cos b * cos a + sin b * sin a := cos_sub b a
  have h6 : cos b * cos a = (C+c)/2 := by
    have h : c = cos b * cos a - sin b * sin a := cos_add b a
    linarith
  have ha : a ∈ Icc 0 (π/2) := (polar_coordinates hz (grid_point hn hi.le)).1
  have hb : b ∈ Icc 0 (π/2) := (polar_coordinates hz (grid_point hn hi)).1
  have hc : 0 ≤ C := cos_nonneg_of_mem_Icc (x := b-a)
    ⟨by linarith [ha.2,hb.1],by linarith [ha.1,hb.2]⟩
  have hu : C ≤ 1 := cos_le_one _
  have hlc : -1 ≤ c := neg_one_le_cos _
  have huc : c ≤ 1 := cos_le_one _
  have hd : 1-C ≤ ratioSq N z := by
    have hr : 0 ≤ ratioSq N z := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h1 hr]
  refine ⟨hc,hu,h1,h4,abs_le.mpr ⟨?_,?_⟩⟩
  · rw [h6] at h2
    change _ ≤ A - ((1+c)/2)^2
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr huc)]
  · rw [h6] at h3
    change A - ((1+c)/2)^2 ≤ _
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+c by linarith)]

noncomputable def corr (c C : ℝ) := 7*c/32 + moment₂ c C / 16 + moment₃ c C / 96

private theorem cell_approx {c C A r : ℝ} (hc : |c| ≤ 1) (hC : 0 ≤ C)
    (hu : C ≤ 1) (hA : A ≤ 1) (ha : 0 ≤ A) (hr : 0 < r)
    (he : 1 - C ^ 2 = r * A) (hb : |A - ((1 + c) / 2) ^ 2| ≤ 2 * z ^ 2 + r) :
    |c*(1-C)/r - (1/8 + corr c C)| ≤ 2*z^2 + 3*r := by
  have hd : 1-C ≤ r := by nlinarith
  have hD : (1-C)/r = A/(1+C) :=
    (div_eq_div_iff hr.ne' (by positivity)).mpr (by linarith)
  have hB : |A/(1+C) - A/2| ≤ r := by
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ (by positivity),
      div_le_iff₀ (by positivity)]
    constructor <;> nlinarith
  have hE : |c*(1-C)/r - c*((1+c)/2)^2/2| ≤ r + (2*z^2+r)/2 := by
    rw [mul_div_assoc,hD,mul_div_assoc,← mul_sub,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) hc).trans
    rw [abs_le] at hB hb ⊢
    constructor <;> linarith
  have h2 : |2*c^2-1| ≤ 1 := by
    have := sq_le_sq.mpr (show |c| ≤ |(1:ℝ)| by simpa using hc)
    rw [abs_le]
    constructor <;> nlinarith
  have h3 : |4*c^3-3*c| ≤ 7 := by
    have hh : |c^3| ≤ 1 := by simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg c) hc 3
    rw [abs_le] at hc hh ⊢
    constructor <;> linarith
  have h4 := mul_le_mul h2 (show |1-C| ≤ r by rwa [abs_of_nonneg (sub_nonneg.mpr hu)])
    (abs_nonneg _) zero_le_one
  have h5 := mul_le_mul h3 (show |1-C^2| ≤ r by
      rw [he,abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right hr.le hA)
    (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 7)
  rw [← abs_mul,abs_le] at h4 h5
  unfold corr moment₂ moment₃
  rw [abs_le] at hE ⊢
  constructor <;> linarith [sq_nonneg z]

noncomputable def scaledSlope (N : ℕ) (z : ℝ) :=
  z * (deriv (sampled N) z + 1) / ratioSq N z

theorem ratio_pos (hn : 0 < N) (hz : 0 < z) : 0 < ratioSq N z :=
  sq_pos_of_pos (div_pos (mesh_sin_pos hn) hz)

/-- No asymptotic premise. The absolute value gives both sides on every grid. -/
theorem slope_certificate (hn : 0 < N) (hz : 0 < z) (hl : z ≤ 1) :
    |scaledSlope N z - (sampled N z + z)/8| ≤
      (sampled N z + z) * (2*z^2 + 3*ratioSq N z) := by
  let f := fun i => mass N z i * midCos N z i * (1 - cos (stepAngle N z i)) / ratioSq N z -
    (mass N z i / 8 + 7/32 * (mass N z i * midCos N z i) +
     1/16 * (mass N z i * moment₂ (midCos N z i) (cos (stepAngle N z i))) +
     1/96 * (mass N z i * moment₃ (midCos N z i) (cos (stepAngle N z i))))
  have hv : ∀ i < N, |f i| ≤ mass N z i * (2*z^2 + 3*ratioSq N z) := by
    intro i hi
    obtain ⟨a,b,c,d,e⟩ := angular_bounds hz hl hi
    have h := cell_approx (c := midCos N z i) (abs_cos_le_one _) a b c (sq_nonneg _)
      (ratio_pos hn hz) d e
    have k := mul_le_mul_of_nonneg_left h (mass_pos N i hz).le
    rw [← abs_of_pos (mass_pos N i hz), ← abs_mul, abs_of_pos (mass_pos N i hz)] at k
    refine le_trans (le_of_eq (congrArg (fun x : ℝ => |x|) ?_)) k
    unfold f corr
    ring
  have hb := (Finset.abs_sum_le_sum_abs f (Finset.range N)).trans
    (Finset.sum_le_sum (fun i hi => hv i (Finset.mem_range.mp hi)))
  obtain ⟨u,v,w⟩ := exact_moments hn hz
  unfold f at hb
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← sampled_gradient hn hz,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, mass_sum,u,v,w] at hb
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < N)
  rw [← abs_of_pos (by positivity : (0:ℝ) < N),← abs_mul,abs_of_pos (by positivity : (0:ℝ) < N)]
  unfold scaledSlope
  convert hb using 1
  · congr 1
    ring
  · ring

end LeanPF.Wu
