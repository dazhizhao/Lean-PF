module

public import LeanPF.Wu2018.Joint
public import LeanPF.Wu2018.Sensitivity

/-! Integrating the fixed-grid derivative estimate with two explicit barriers. -/

@[expose] public section
namespace LeanPF.Wu
open Real Filter Set
open scoped Topology

variable {N : ℕ} {z : ℝ}

noncomputable def buffer (N : ℕ) (z : ℝ) := 6 * ratioSq N z + 1 / (N * z)

private theorem controlled (hn : 0 < N) (hz : 0 < z) (hr : 1 ≤ N * z)
    {t : ℝ} (ht : t ∈ Ioo z 1) :
    |scaledSlope N t - 1/8| ≤ 4*t + buffer N z := by
  have hp := hz.trans ht.1
  have hs := (sampled_error t hp ht.2 N hn).trans
    (div_le_div_of_nonneg_right (sub_le_self _ hp.le) (by positivity))
  rw [show (1/t)/N = 1/(N*t) by ring] at hs
  have he := hs.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left ht.1.le (Nat.cast_nonneg _)))
  have hb := one_div_le_one_div_of_le zero_lt_one hr
  have hm : sampled N t + t ≤ 2 := by linarith [(abs_le.mp he).2]
  have hv : ratioSq N t ≤ ratioSq N z := by
    have h := mesh_sin_pos hn
    exact pow_le_pow_left₀ (div_nonneg h.le hp.le)
      (div_le_div_of_nonneg_left h.le hz ht.1.le) 2
  have h0 := ratio_pos hn hp
  have hu := (slope_certificate hn hp ht.2.le).trans
    (mul_le_mul_of_nonneg_right hm (by positivity))
  rw [abs_le] at he hu ⊢
  unfold buffer
  constructor <;> nlinarith [ht.2]

private theorem decrease {f : ℝ → ℝ} (h : z < 1)
    (hd : ∀ x ∈ Icc z 1, DifferentiableAt ℝ f x)
    (hf : ∀ x ∈ Ioo z 1, deriv f x ≤ 0) : f 1 ≤ f z := by
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f (deriv f) h
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).hasDerivAt)
  have hh := hf x hx
  rw [e, div_le_iff₀ (sub_pos.mpr h)] at hh
  linarith

/-- Uniform two-sided value estimate from the proven derivative estimate and W_N(1)=0. -/
theorem value_certificate (hn : 0 < N) (hz : z ∈ Ioo (0 : ℝ) 1) (hr : 1 ≤ N * z) :
    |(sampled N z - (1-z)) / ratioSq N z + (1-z^2)/16| ≤ 4*z + buffer N z/2 := by
  let E := buffer N z
  let D := sin (mesh N)^2
  let f := fun t : ℝ => (sampled N t - (1-t))/D + (1/t^2-1)/16
  let b := fun t : ℝ => 4/t + E/(2*t^2)
  have hs := mesh_sin_pos hn
  have hD : 0 < D := by unfold D; positivity
  have hE : 0 < E := add_pos (mul_pos (by norm_num) (ratio_pos hn hz.1))
    (one_div_pos.mpr (mul_pos (by positivity) hz.1))
  have df (x : ℝ) (hx : 0 < x) :
      HasDerivAt f ((scaledSlope N x - 1/8)/x^3) x := by
    have p := (hasDerivAt_id' x).pow 2
    have q := ((sampled_differentiable N hx).hasDerivAt.fun_sub
      ((hasDerivAt_id' x).const_sub 1)).div_const D
    have r := (hasDerivAt_const x (1:ℝ)).div p (pow_ne_zero 2 hx.ne')
    apply (q.fun_add ((r.sub_const 1).div_const 16)).congr_deriv
    simp only [Pi.pow_apply,scaledSlope,ratioSq,D]
    field_simp
    ring
  have db (x : ℝ) (hx : 0 < x) :
      HasDerivAt b (-(4*x+E)/x^3) x := by
    have p := hasDerivAt_id' x
    apply (((hasDerivAt_const x (4:ℝ)).div p hx.ne').fun_add
      ((hasDerivAt_const x E).div ((p.pow 2).const_mul 2)
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hx.ne')))).congr_deriv
    simp only [Pi.pow_apply]
    field_simp
    ring
  have u := decrease (f := fun x => b x + f x) hz.2
    (fun x h => ((db x (hz.1.trans_le h.1)).fun_add (df x (hz.1.trans_le h.1))).differentiableAt)
    (fun x h => by
      have hp := hz.1.trans h.1
      rw [((db x hp).fun_add (df x hp)).deriv,← add_div]
      exact div_nonpos_of_nonpos_of_nonneg (by
        unfold E; linarith [(abs_le.mp (controlled hn hz.1 hr h)).2]) (by positivity))
  have v := decrease (f := fun x => b x - f x) hz.2
    (fun x h => ((db x (hz.1.trans_le h.1)).fun_sub (df x (hz.1.trans_le h.1))).differentiableAt)
    (fun x h => by
      have hp := hz.1.trans h.1
      rw [((db x hp).fun_sub (df x hp)).deriv,← sub_div]
      exact div_nonpos_of_nonpos_of_nonneg (by
        unfold E; linarith [(abs_le.mp (controlled hn hz.1 hr h)).1]) (by positivity))
  have he : f 1 = 0 := by simp [f,sampled,cell,invY]
  have hp : 0 < b 1 := by unfold b; positivity
  have hv : |f z| ≤ b z := abs_le.mpr ⟨by linarith, by linarith⟩
  have ht := mul_le_mul_of_nonneg_left hv (sq_nonneg z)
  rw [← abs_of_nonneg (sq_nonneg z),← abs_mul,abs_of_nonneg (sq_nonneg z)] at ht
  have h0 := hz.1
  convert ht using 1
  · congr 1
    unfold f D ratioSq
    field_simp
  · unfold b E
    field_simp

/-- Sharp leading term on every path with Nz→∞ and z→0 from above. -/
theorem value_asymptotic {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝[>] 0))
    (hr : Tendsto (fun n : ℕ => (n:ℝ)*x n) atTop atTop) :
    Tendsto (fun n => (sampled n (x n) - (1-x n)) / (mesh n ^ 2 / x n ^ 2))
      atTop (𝓝 (-(1/16))) := by
  have ht := hx.mono_right nhdsWithin_le_nhds
  have hb := ((phase_ratio_zero hr).const_mul 6).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hr)
  have he := (ht.const_mul 4).add (hb.div_const 2)
  have hv := (((ht.pow 2).sub_const 1).div_const 16)
  rw [mul_zero, mul_zero, add_zero, zero_div, add_zero] at he
  norm_num at hv
  have h : Tendsto (fun n => (sampled n (x n) - (1-x n))/ratioSq n (x n))
      atTop (𝓝 (-(1/16))) := by
    have l := hv.sub he
    have u := hv.add he
    rw [sub_zero] at l
    rw [add_zero] at u
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l u ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop (0:ℕ), hx.eventually (Ioo_mem_nhdsGT zero_lt_one),
        hr.eventually (eventually_ge_atTop 1)] with n hn hp hnz <;>
      have h := abs_le.mp (value_certificate hn hp hnz) <;>
      unfold buffer at h <;> linarith
  have hH : Tendsto mesh atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hs := (continuous_sinc.tendsto 0).comp hH
  rw [sinc_zero] at hs
  have ha := h.mul (hs.pow 2)
  rw [one_pow, mul_one] at ha
  apply ha.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),hx.eventually self_mem_nhdsWithin] with n hn hp
  change 0 < x n at hp
  have h0 := mesh_sin_pos hn
  have hm : 0 < mesh n := div_pos pi_div_two_pos (by positivity)
  simp only [Function.comp_apply,ratioSq,sinc_of_ne_zero hm.ne']
  field_simp

end LeanPF.Wu
