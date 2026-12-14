module

public import LeanPF.Wu2018.Resolution

/-! Exact angular moments and the derivative of the P1 observation.
The mesh is held fixed. All angular increments refer to positive z. -/

@[expose] public section
namespace LeanPF.Wu
open Real Set Filter
open scoped Topology

noncomputable def angle (N : ℕ) (z : ℝ) (i : ℕ) := polar z (node N i)
noncomputable def stepAngle (N : ℕ) (z : ℝ) (i : ℕ) :=
  angle N z (i+1) - angle N z i
noncomputable def midCos (N : ℕ) (z : ℝ) (i : ℕ) :=
  cos (angle N z (i+1) + angle N z i)
noncomputable def mass (N : ℕ) (z : ℝ) (i : ℕ) := cell N i z + z
noncomputable def ratioSq (N : ℕ) (z : ℝ) := (sin (mesh N) / z)^2
noncomputable def moment₂ (c C : ℝ) := 2*(2*c^2-1)*C
noncomputable def moment₃ (c C : ℝ) := (4*c^3-3*c)*(4*C^2-1)

variable {N i : ℕ} {z : ℝ}

theorem mass_eq (N i : ℕ) (z : ℝ) :
    mass N z i = z * invY z (node N i) * invY z (node N (i+1)) := by
  unfold mass cell
  ring

theorem mass_pos (N i : ℕ) (hz : 0 < z) : 0 < mass N z i := by
  rw [mass_eq]
  exact mul_pos (mul_pos hz (one_div_pos.mpr
    (Real.sqrt_pos.mpr (opening_denom_pos z _ hz))))
    (one_div_pos.mpr (Real.sqrt_pos.mpr (opening_denom_pos z _ hz)))

theorem mesh_sin_pos (hn : 0 < N) : 0 < sin (mesh N) := by
  have h : mesh N ≤ π / 2 := by simpa [node] using (grid_point (i := 1) hn hn).2
  exact sin_pos_of_pos_of_lt_pi (div_pos pi_div_two_pos (by positivity))
    (h.trans_lt (half_lt_self pi_pos))

theorem angle_first (N : ℕ) (z : ℝ) : angle N z 0 = 0 := by simp [angle,polar,node]
theorem angle_last (hn : 0 < N) (z : ℝ) : angle N z N = π / 2 := by
  simp [angle,polar,end_node hn,invY]

theorem mass_sum (N : ℕ) (z : ℝ) :
    ∑ i ∈ Finset.range N, mass N z i = (N : ℝ)*(sampled N z + z) := by
  by_cases h : N = 0
  · simp [h]
  simp only [mass,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,sampled]
  field_simp

private theorem harmonic (k a b : ℝ) :
    sin (2*k*b)-sin (2*k*a) = 2*sin (k*(b-a))*cos (k*(b+a)) := by
  rw [sin_sub_sin,show (2*k*b-2*k*a)/2=k*(b-a) by ring,
    show (2*k*b+2*k*a)/2=k*(b+a) by ring]

private theorem vanish {k : ℝ} {f : ℕ → ℝ} (hn : 0 < N) (hk : sin (k * π) = 0)
    (h : ∀ i < N, sin (k * stepAngle N z i) *
      cos (k * (angle N z (i + 1) + angle N z i)) = sin (mesh N) * f i) :
    ∑ i ∈ Finset.range N, f i = 0 := by
  let F := fun j => sin (2*k*angle N z j)
  have ht : 2 * sin (mesh N) * (∑ i ∈ Finset.range N, f i) = 0 := by
    calc
      _ = ∑ i ∈ Finset.range N, (F (i+1) - F i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        unfold F
        rw [harmonic, mul_assoc,show angle N z (i+1)-angle N z i = stepAngle N z i from rfl,
          mul_assoc, h i (Finset.mem_range.mp hi)]
      _ = 0 := by
        rw [Finset.sum_range_sub]
        simp only [F,angle_first,angle_last hn, mul_zero, sin_zero,sub_zero,
          show 2*k*(π / 2) = k * π by ring,hk]
  exact (mul_eq_zero.mp ht).resolve_left (mul_pos two_pos (mesh_sin_pos hn)).ne'

/-- The first three Fourier moments telescope on the quarter ellipse. -/
theorem exact_moments (hn : 0 < N) (hz : 0 < z) :
    (∑ i ∈ Finset.range N, mass N z i * midCos N z i) = 0 ∧
    (∑ i ∈ Finset.range N, mass N z i * moment₂ (midCos N z i) (cos (stepAngle N z i))) = 0 ∧
    (∑ i ∈ Finset.range N, mass N z i * moment₃ (midCos N z i) (cos (stepAngle N z i))) = 0 := by
  have hs : ∀ i < N, sin (stepAngle N z i) = sin (mesh N)*mass N z i :=
    fun _ hi => (sine_increment hz hi).2
  refine ⟨vanish (z := z) (k := 1) hn (by simp) ?_,
    vanish (z := z) (k := 2) hn (by rw [sin_two_mul,sin_pi]; ring) ?_,
    vanish (z := z) (k := 3) hn (by rw [sin_three_mul,sin_pi]; ring) ?_⟩
  · intro i hi
    rw [one_mul, one_mul, hs i hi, mul_assoc]
    rfl
  · intro i hi
    rw [sin_two_mul,cos_two_mul,hs i hi]
    unfold moment₂ midCos
    ring
  · intro i hi
    rw [sin_three_mul,cos_three_mul]
    set d := stepAngle N z i
    rw [show 3*sin d-4*sin d^3 = sin d*(4*cos d^2-1) by
      linear_combination -4*sin d * Real.sin_sq_add_cos_sq d,hs i hi]
    unfold moment₃ midCos
    ring

private theorem inv_grad (hz : 0 < z) {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) :
    HasDerivAt (fun x => invY x t) (-invY z t * cos (polar z t)^2 / z) z := by
  have hd := opening_denom_pos z t hz
  have h := ((((hasDerivAt_id' z).pow 2).const_sub 1).mul_const (cos t^2)).const_sub 1
  have hi := (h.sqrt hd.ne').inv (Real.sqrt_pos.mpr hd).ne'
  simp only [one_div, invY] at *
  rw [(polar_coordinates hz ht).2.2]
  unfold invY
  apply hi.congr_deriv
  simp only [one_div, Pi.pow_apply]
  field_simp
  ring

theorem mass_gradient (hi : i < N) (hz : 0 < z) :
    HasDerivAt (fun x => mass N x i)
      (-(mass N z i * midCos N z i * cos (stepAngle N z i)) / z) z := by
  have hn := (Nat.zero_le i).trans_lt hi
  have h := ((hasDerivAt_id' z).mul (inv_grad hz (grid_point hn hi.le))).mul
    (inv_grad hz (grid_point hn hi))
  simp only [mass_eq,midCos,stepAngle,angle]
  apply h.congr_deriv
  have aux (a b : ℝ) : cos (b+a)*cos (b-a) = cos a^2+cos b^2-1 := by
    rw [cos_add,cos_sub]
    linear_combination sin a^2 * -(Real.sin_sq_add_cos_sq b) +
      (cos b^2-1) * Real.sin_sq_add_cos_sq a
  rw [mul_assoc (z*_ * _), aux]
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- Positive z only. The cancelled moment is essential at fine resolutions. -/
theorem sampled_gradient (hn : 0 < N) (hz : 0 < z) :
    z * (deriv (sampled N) z + 1) * N =
      ∑ i ∈ Finset.range N, mass N z i * midCos N z i * (1-cos (stepAngle N z i)) := by
  have hN : (0:ℝ) < N := by positivity
  have h := HasDerivAt.fun_sum (u := Finset.range N)
    (fun i hi => mass_gradient (Finset.mem_range.mp hi) hz)
  have he : (fun x => ∑ i ∈ Finset.range N, mass N x i) =
      fun x => (N:ℝ)*(sampled N x + x) := funext (mass_sum N)
  rw [he] at h
  have hd := ((h.const_mul (1/(N:ℝ))).fun_sub (hasDerivAt_id' z))
  have eq : (fun x => 1/(N:ℝ)*((N:ℝ)*(sampled N x+x))-x) = sampled N := by
    ext x
    field_simp
    ring
  rw [eq] at hd
  rw [hd.deriv, ← Finset.sum_div, Finset.sum_neg_distrib]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, (exact_moments hn hz).1]
  field_simp
  ring

end LeanPF.Wu
