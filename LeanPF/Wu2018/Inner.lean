module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # One-cell angular estimates for the coupled inner recurrence -/

@[expose] public section

namespace LeanPF.Wu

open Real Set

/-- Mean of the square of a linear interpolant with endpoint values 1 and q. -/
noncomputable def innerM (q : ℝ) : ℝ := (1 + q + q ^ 2) / 3

noncomputable def innerA (q δ : ℝ) : ℝ := q - 1 - (q + 2) * δ ^ 2 / 6
noncomputable def innerB (q δ : ℝ) : ℝ := q * (q - 1 + (1 + 2 * q) * δ ^ 2 / 6)
noncomputable def innerC (q δ : ℝ) : ℝ := innerM q * δ

/-- Nonnegative remainder after clearing the tangent inequality. -/
theorem inner_polynomial {q δ : ℝ} (hq : 1 ≤ q) (hA : 0 ≤ innerA q δ) :
    0 ≤ (innerC q δ ^ 2 + innerA q δ * innerB q δ) * (1 + δ ^ 2 / 3) -
      q * (innerB q δ - innerA q δ) := by
  have hm : 0 ≤ innerM q := by unfold innerM; positivity
  have hr : 0 ≤ q - 1 := sub_nonneg.mpr hq
  calc
    0 ≤ (q - 1) ^ 2 * (innerM q / 3 + q / 2) * δ ^ 2 +
        ((4 * (q - 1) ^ 4 + 12 * (q - 1) ^ 3 + 3 * (q - 1) ^ 2 + 9) / 108 +
          q * (2 * q + 1) * innerA q δ / 18) * δ ^ 4 := by positivity
    _ = _ := by unfold innerC innerM innerA innerB; ring

/-- Cubic lower bound on the positive branch of the tangent. -/
theorem inner_tan_cubic {x : ℝ} (hx : 0 ≤ x) (hu : x < π / 2) :
    x * (1 + x ^ 2 / 3) ≤ tan x := by
  let f := fun t : ℝ => tan t - t - t ^ 3 / 3
  have hf (t : ℝ) (ht : t ∈ Ico 0 (π / 2)) : HasDerivAt f (tan t ^ 2 - t ^ 2) t := by
    have hc : cos t ≠ 0 := (cos_pos_of_mem_Ioo
      (Ico_subset_Ioo_left (neg_lt_zero.mpr pi_div_two_pos) ht)).ne'
    have hd := ((hasDerivAt_tan hc).sub (hasDerivAt_id' t)).sub
      (((hasDerivAt_id' t).pow 3).div_const 3)
    convert hd using 1
    rw [one_div, ← inv_one_add_tan_sq hc, inv_inv]
    ring
  have hmono : MonotoneOn f (Ico 0 (π / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have h := interior_subset ht
    rw [(hf t h).deriv]
    exact sub_nonneg.mpr (pow_le_pow_left₀ h.1 (le_tan h.1 h.2) 2)
  have h := hmono (left_mem_Ico.mpr pi_div_two_pos) ⟨hx, hu⟩ hx
  simp only [f, tan_zero] at h
  linarith

/-- Each cell's angular increment is bounded by its compliance contribution. -/
theorem inner_angle {q δ : ℝ} (hq : 1 ≤ q) (hd : 0 < δ) (hA : 0 ≤ innerA q δ) :
    arctan (innerB q δ / innerC q δ) - arctan (innerA q δ / innerC q δ) ≤
      δ * innerM q / q := by
  have hq' : 0 < q := by linarith
  have hm : q ≤ innerM q := by unfold innerM; nlinarith [sq_nonneg (q - 1)]
  have hr : 0 ≤ q - 1 := sub_nonneg.mpr hq
  have hB : 0 ≤ innerB q δ := by unfold innerB; positivity
  have hC : 0 < innerC q δ := mul_pos (hq'.trans_le hm) hd
  have hD : 0 < innerC q δ ^ 2 + innerA q δ * innerB q δ := by positivity
  let θ := arctan (innerB q δ / innerC q δ) - arctan (innerA q δ / innerC q δ)
  have ht : tan θ = innerC q δ * (innerB q δ - innerA q δ) /
      (innerC q δ ^ 2 + innerA q δ * innerB q δ) := by
    unfold θ
    rw [tan_sub' ⟨arctan_ne_mul_pi_div_two, arctan_ne_mul_pi_div_two⟩, tan_arctan, tan_arctan]
    have hd' : 0 < 1 + innerB q δ / innerC q δ * (innerA q δ / innerC q δ) := by positivity
    field_simp
  have hb : tan θ ≤ innerC q δ / q * (1 + δ ^ 2 / 3) := by
    rw [ht, div_le_iff₀ hD, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hq']
    linarith only [mul_nonneg hC.le (inner_polynomial hq hA)]
  rw [mul_comm δ]
  change θ ≤ innerC q δ / q
  by_contra! h
  have hδ : δ ≤ innerC q δ / q :=
    (le_div_iff₀ hq').mpr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hm hd.le)
  have hx := hδ.trans h.le
  have hu : θ < π / 2 := lt_of_le_of_lt
    (sub_le_self _ (arctan_nonneg.mpr (div_nonneg hA hC.le))) (arctan_lt_pi_div_two _)
  have hlt : innerC q δ / q * (1 + δ ^ 2 / 3) < θ * (1 + θ ^ 2 / 3) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right h (by positivity))
      (mul_le_mul_of_nonneg_left (by linarith [pow_le_pow_left₀ hd.le hx 2]) (hd.trans_le hx).le)
  exact (not_lt_of_ge hb) (hlt.trans_le (inner_tan_cubic (hd.trans_le hx).le hu))

/-- Derivative of the centre cell angular deficit after subtracting the cubic bound. -/
noncomputable def innerFirstSlope (d : ℝ) : ℝ :=
  d ^ 4 * (2376 + 36 * d ^ 2 - 189 * d ^ 4 - 27 * d ^ 6 - d ^ 8) /
    (4 * (d ^ 10 + 31 * d ^ 8 + 309 * d ^ 6 + 1188 * d ^ 4 + 1728 * d ^ 2 + 1296))

noncomputable def innerFirstGap (d : ℝ) : ℝ :=
  d - arctan (d * (d ^ 2 + 3) * (d ^ 2 + 12) / (d ^ 4 + 6 * d ^ 2 + 36)) - d ^ 3 / 12

private theorem deriv_angle_ratio {p r : ℝ → ℝ} {x p' r' : ℝ}
    (hp : HasDerivAt p p' x) (hr : HasDerivAt r r' x) (h : 0 < r x) :
    HasDerivAt (fun t => arctan (p t / r t)) ((p' * r x - p x * r') / (r x ^ 2 + p x ^ 2)) x := by
  convert (hp.div hr h.ne').arctan using 1
  simp only [Pi.div_apply]
  field_simp

theorem inner_first_deriv (d : ℝ) : HasDerivAt innerFirstGap (innerFirstSlope d) d := by
  have hi := hasDerivAt_id' d
  have hp := (hi.mul ((hi.pow 2).add_const 3)).mul ((hi.pow 2).add_const 12)
  have hr := ((hi.pow 4).add ((hi.pow 2).const_mul 6)).add_const 36
  have ha := deriv_angle_ratio hp hr (by simp only [Pi.add_apply, Pi.pow_apply]; positivity)
  convert! (hi.sub ha).sub ((hi.pow 3).div_const 12) using 1
  simp only [innerFirstSlope, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

/-- The centre cell has a strictly positive angular deficit of at least d³/12. -/
theorem inner_first_cell {d : ℝ} (hd : 0 < d) (hu : d < π / 2) :
    d ^ 3 / 12 ≤ d - arctan (d * (d ^ 2 + 3) * (d ^ 2 + 12) / (d ^ 4 + 6 * d ^ 2 + 36)) := by
  have hmono : MonotoneOn innerFirstGap (Ico 0 (π / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun t _ => (inner_first_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (inner_first_deriv t).differentiableAt.differentiableWithinAt)
    intro t ht
    have h := interior_subset ht
    have ht' : t ≤ 8 / 5 := by linarith [h.2, pi_lt_d2]
    have hp : 0 ≤ 2376 + 36 * t ^ 2 - 189 * t ^ 4 - 27 * t ^ 6 - t ^ 8 := by
      linarith only [sq_nonneg t, pow_le_pow_left₀ h.1 ht' 4, pow_le_pow_left₀ h.1 ht' 6,
        pow_le_pow_left₀ h.1 ht' 8]
    rw [(inner_first_deriv t).deriv]
    unfold innerFirstSlope
    exact div_nonneg (mul_nonneg (by positivity) hp) (by positivity)
  have h := hmono (left_mem_Ico.mpr pi_div_two_pos) ⟨hd.le, hu⟩ hd.le
  rw [show innerFirstGap 0 = 0 by simp [innerFirstGap]] at h
  exact sub_nonneg.mp h

end LeanPF.Wu
