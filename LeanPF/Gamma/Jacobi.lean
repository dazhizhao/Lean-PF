module

public import LeanPF.Gamma.Energy

/-!
# The two-trace Jacobi bound on a subcritical interval

A linear combination of two Riccati terms calibrates the quadratic functional.
Only the midpoint cosine appears in the denominator along the path.
-/

@[expose] public section
namespace LeanPF.Gamma

open Real Set Filter MeasureTheory
open scoped Topology

variable {a d : ℝ} {f : ℝ → ℝ}

private noncomputable def jacobiPrimitive (k m : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (2 * k * f x - sin (x - m) * (f x * f x + k ^ 2)) / cos (x - m)

private theorem jacobi_derivative (k m : ℝ) {x : ℝ} (hx : cos (x - m) ≠ 0)
    (hf : DifferentiableAt ℝ f x) :
    deriv (jacobiPrimitive k m f) x = deriv f x ^ 2 - f x ^ 2 -
      ((cos (x - m) * deriv f x + sin (x - m) * f x - k) / cos (x - m)) ^ 2 := by
  have he := hf.hasDerivAt
  have ht := (hasDerivAt_id' x).sub_const m
  have hh := ((he.const_mul (2 * k)).sub
    (ht.sin.mul ((he.mul he).add_const (k ^ 2)))).div ht.cos hx
  apply hh.deriv.trans
  dsimp only [Pi.mul_apply,Pi.sub_apply]
  field_simp
  linarith only [congrArg (fun y => k ^ 2 * y) (sin_sq_add_cos_sq (x - m))]

private theorem jacobi_ac (k m : ℝ) (h : AbsolutelyContinuousOnInterval f a d)
    (hc : ∀ x ∈ uIcc a d, cos (x - m) ≠ 0) :
    AbsolutelyContinuousOnInterval (jacobiPrimitive k m f) a d := by
  have hsin : ContDiffOn ℝ 1 (fun x => sin (x - m)) (uIcc a d) := by fun_prop
  have hcos : ContDiffOn ℝ 1 (fun x => cos (x - m)) (uIcc a d) := by fun_prop
  have hk : ContDiffOn ℝ 1 (fun _ => k ^ 2) (uIcc a d) := contDiff_const.contDiffOn
  unfold jacobiPrimitive
  simp only [div_eq_mul_inv]
  exact ((h.const_mul (2 * k)).sub (hsin.absolutelyContinuousOnInterval.mul
    ((h.mul h).add hk.absolutelyContinuousOnInterval))).mul
      (hcos.inv hc).absolutelyContinuousOnInterval

private theorem jacobi_traces (ha : a < d) (hd : d - a < π) (f : ℝ → ℝ) :
    let m := (a + d) / 2
    let k := (f d - f a) / (2 * sin ((d - a) / 2))
    jacobiPrimitive k m f d - jacobiPrimitive k m f a =
      ((f a ^ 2 + f d ^ 2) * cos (d - a) - 2 * f a * f d) / sin (d - a) := by
  let r := (d - a) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr ha)
  have hr' : r < π / 2 := by unfold r; linarith
  have hs := Real.sin_pos_of_pos_of_lt_pi hr (by linarith [pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (x := r) ⟨by linarith [pi_pos],hr'⟩
  have he₁ : cos (d - a) = 1 - 2 * sin r ^ 2 := by
    rw [← cos_two_mul_eq_one_sub,show 2 * r = d - a by unfold r; ring]
  have he₂ : sin (d - a) = 2 * sin r * cos r := by
    rw [← sin_two_mul,show 2 * r = d - a by unfold r; ring]
  dsimp only [jacobiPrimitive]
  rw [show d - (a + d) / 2 = r by unfold r; ring,
    show a - (a + d) / 2 = -r by unfold r; ring,sin_neg,cos_neg,he₁,he₂]
  rw [show (d - a) / 2 = r from rfl]
  field_simp
  ring

/-- On any subcritical interval, the quadratic action is bounded below by
the action of the harmonic interpolant between the endpoint traces. -/
theorem jacobi (ha : a < d) (hd : d - a < π) (h : AbsolutelyContinuousOnInterval f a d)
    (hi : IntervalIntegrable (fun x => deriv f x ^ 2) volume a d) :
    ((f a ^ 2 + f d ^ 2) * cos (d - a) - 2 * f a * f d) / sin (d - a) ≤
      ∫ t in a..d, deriv f t ^ 2 - f t ^ 2 := by
  let m := (a + d) / 2
  let k := (f d - f a) / (2 * sin ((d - a) / 2))
  have hc (x : ℝ) (hx : x ∈ uIcc a d) : cos (x - m) ≠ 0 := by
    rw [uIcc_of_le ha.le] at hx
    apply (cos_pos_of_mem_Ioo _).ne'
    unfold m
    constructor <;> linarith [hx.1,hx.2]
  have hp := jacobi_ac k m h hc
  calc
    _ = jacobiPrimitive k m f d - jacobiPrimitive k m f a := (jacobi_traces ha hd f).symm
    _ = ∫ t in a..d, deriv (jacobiPrimitive k m f) t := hp.integral_deriv_eq_sub.symm
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_ae_restrict ha.le hp.intervalIntegrable_deriv
        (hi.sub (h.continuousOn.pow 2).intervalIntegrable)
      rw [← uIcc_of_le ha.le]
      filter_upwards [ae_restrict_mem measurableSet_uIcc,
        ae_restrict_of_ae h.ae_differentiableAt] with x hx hf
      exact (jacobi_derivative k m (hc x hx) (hf hx)).trans_le (sub_le_self _ (sq_nonneg _))

end LeanPF.Gamma
