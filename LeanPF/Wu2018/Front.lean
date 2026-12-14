module

public import LeanPF.Wu2018.Harmonics
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Centre equations at fixed front. B (exact condensation) and C (two P1 fields)
have different element compliances. No existence assumption is needed for C's obstruction. -/

@[expose] public section
namespace LeanPF.Wu
open Real Filter Set MeasureTheory
open scoped Topology

noncomputable def stiffnessB (H : ℝ) := 2 + H^2/3
noncomputable def stencil (H : ℝ) := (2 - 2*H^2/3)/stiffnessB H
noncomputable def elementB (H v r u : ℝ) :=
  (u-v)^2/H + H*(1+r-(u^2+u*v+v^2)/3-r/(u*v))

/-- Vary left integrity at fixed squared stress r in the exact condensed potential. -/
theorem centre_B {H v r z : ℝ} (h : 0 < H) (hv : 0 < v) (hz : 0 < z) :
    deriv (elementB H v r) z = 0 ↔
    r = z^2 * stiffnessB H * v * (v-stencil H*z)/H^2 := by
  have p := hasDerivAt_id' z
  have q := (((p.pow 2).add (p.mul_const v)).add_const (v^2)).div_const 3
  have s := (hasDerivAt_const z r).div (p.mul_const v) (mul_pos hz hv).ne'
  have k := (((p.sub_const v).pow 2).div_const H).add
    (((q.const_sub (1+r)).sub s).const_mul H)
  have eq : deriv (elementB H v r) z =
      (r*H^2-z^2*v*(stiffnessB H*v-(2-2*H^2/3)*z))/(H*z^2*v) := by
    apply HasDerivAt.deriv
    apply k.congr_deriv
    unfold stiffnessB
    field_simp
    ring
  have hb : 0 < stiffnessB H := by unfold stiffnessB; positivity
  rw [eq,div_eq_zero_iff]
  unfold stencil
  rw [or_iff_left (by positivity),sub_eq_zero]
  field_simp

/-- The actual opening is split into the central reciprocal-product cell and
the finite remaining sum. T is the unnormalised sum over those other cells. -/
noncomputable def openingB (N : ℕ) (v T : ℝ → ℝ) (z : ℝ) :=
  let H := mesh N
  let s := z * √(stiffnessB H * v z * (v z - stencil H*z))/H
  s*((1/(z*v z) + T z)/N - 1)

/-- Conditional only on the regular continuation of noncentral coordinates. -/
theorem endpoint_B {N : ℕ} (hn : 0 < N) {v T : ℝ → ℝ} {a t : ℝ}
    (ha : 0 < a) (hv : Tendsto v (𝓝[>] 0) (𝓝 a)) (ht : Tendsto T (𝓝[>] 0) (𝓝 t)) :
    Tendsto (openingB N v T) (𝓝[>] 0) (𝓝 (√(stiffnessB (mesh N))/(mesh N*N))) := by
  have hz : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let H := mesh N
  have hn' : 0 < (N : ℝ) := by positivity
  have hp : 0 < H := div_pos pi_div_two_pos hn'
  have hb : 0 < stiffnessB H := by unfold stiffnessB; positivity
  have r := (((hv.const_mul (stiffnessB H)).mul
    (hv.sub (hz.const_mul (stencil H)))).sqrt).div_const H
  have w := r.mul ((((tendsto_const_nhds (x := (1:ℝ))).div hv ha.ne').add
    (hz.mul ht)).div_const (N:ℝ) |>.sub hz)
  rw [mul_zero,sub_zero,zero_mul,add_zero,sub_zero,mul_assoc,← sq,
    Real.sqrt_mul hb.le,Real.sqrt_sq ha.le] at w
  have eq : √(stiffnessB H)*a/H*(1/a/N) = √(stiffnessB H)/(H*N) := by field_simp
  rw [eq] at w
  apply w.congr'
  filter_upwards [self_mem_nhdsWithin,hv.eventually (lt_mem_nhds ha)] with x hx hvx
  change 0 < x at hx
  unfold openingB
  simp only [H,Pi.div_apply]
  field_simp

theorem refined_endpoint_B :
    Tendsto (fun n : ℕ => √(stiffnessB (mesh n))/(mesh n*n)) atTop (𝓝 (2*√2/π)) ∧
    (9:ℝ)/10 < 2*√2/π ∧ 2*√2/π < (19:ℝ)/20 := by
  have hH : Tendsto mesh atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((((hH.pow 2).div_const 3).const_add 2).sqrt).div_const (π/2)
  rw [zero_pow (by decide : 2 ≠ 0),zero_div,add_zero,
    show √2/(π/2) = 2*√2/π by ring] at h
  refine ⟨h.congr' ?_,?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [show mesh n*n=π/2 by unfold mesh; field_simp]
    rfl
  · have h1 : (14142:ℝ)/10000 < √2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have h2 : √2 < (142:ℝ)/100 := by
      rw [Real.sqrt_lt (by norm_num) (by norm_num)]
      norm_num
    rw [lt_div_iff₀ pi_pos,div_lt_iff₀ pi_pos]
    constructor <;> linarith [pi_lt_d4,pi_gt_d2]

/-- P1 displacement samples the arithmetic mean stiffness, at g=1 and A=4. -/
noncomputable def meanC (v : ℝ) :=
  ∫ u in (0 : ℝ)..1, (u*v)^2 / (4-3*(u*v)^2)

theorem average_bound {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    meanC v ≤ (1/12 + 3/80 + 9/112)*v^2 := by
  let f := fun u : ℝ => (u*v)^2 / (4-3*(u*v)^2)
  let p := fun u : ℝ => u^2/4 + 3*u^4/16 + 9*u^6/16
  have hs (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ u*v ∧ u*v ≤ 1 :=
    ⟨mul_nonneg hu.1 hv.1,(mul_le_of_le_one_right hu.1 hv.2).trans hu.2⟩
  have hp (u) (hu : u ∈ Icc (0 : ℝ) 1) : 1 ≤ 4-3*(u*v)^2 := by nlinarith [hs u hu]
  have hi : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun u hu => (zero_lt_one.trans_le (hp u hu)).ne')
  have hm (u) (hu : u ∈ Icc (0 : ℝ) 1) : f u ≤ p u * v^2 := by
    have hv2 : v^2 ≤ 1 := by nlinarith [hv.1,hv.2]
    have h1 := mul_le_mul_of_nonneg_left hv2 (sq_nonneg u)
    have le : f u ≤ u^2*v^2/(4-3*u^2) := by
      have hu2 : u^2 ≤ 1 := by nlinarith [hu.1,hu.2]
      unfold f
      rw [mul_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    apply le.trans
    rw [mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg v)
    rw [div_le_iff₀ (by nlinarith [hu.1,hu.2] : 0 < 4-3*u^2)]
    unfold p
    nlinarith [mul_nonneg (show 0 ≤ 1-u^2 by nlinarith [hu.1,hu.2]) (show 0 ≤ u^6 by positivity)]
  have h := intervalIntegral.integral_mono_on zero_le_one hi
    ((show Continuous (fun u => p u*v^2) by unfold p; fun_prop).intervalIntegrable _ _) hm
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_mul_const]
  congr 1
  unfold p
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add] <;>
    try exact (by apply Continuous.intervalIntegrable; fun_prop)
  simp only [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
    integral_pow,one_pow]
  norm_num

/-- Exact-integration C: centre lower-bound KKT at y0=0 and its first positive
neighbour preclude a load ≤1. The first-cell displacement is a lower bound on U. -/
theorem centre_obstruction {s H v U : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1)
    (hs : 0 ≤ s) (hh : 0 < H) (ho : 0 < meanC v)
    (hk : 4 * stiffnessB H * v ^ 2 * meanC v ≤ s ^ 2 * H ^ 2)
    (hu : s * H / (2 * π * meanC v) ≤ U) : 1 < U := by
  have hm := average_bound (Ioc_subset_Icc_self hv)
  have hp : π^2 < (3.15:ℝ)^2 := by nlinarith [pi_lt_d2,pi_pos]
  have ht : π^2 * meanC v < 2*v^2 := by
    nlinarith [mul_lt_mul_of_pos_right hp ho, sq_pos_of_pos hv.1]
  have h2 : (2*π*meanC v)^2 < (s*H)^2 := by
    unfold stiffnessB at hk
    nlinarith [mul_lt_mul_of_pos_right ht ho,
      show 0 ≤ H^2*v^2*meanC v by positivity]
  apply lt_of_lt_of_le _ hu
  rw [one_lt_div (by positivity)]
  nlinarith [pi_pos, mul_pos pi_pos ho,mul_nonneg hs hh.le]

end LeanPF.Wu
