module

public import LeanPF.Wu2018.Sampling

/-! # Exact P1 compliance and fixed-integrity convergence
The estimate compares the exact angular field and its piecewise affine interpolant.
It concerns postprocessing at prescribed stress, independently of any discrete solver.
-/

public section
open Real Set Filter MeasureTheory
open scoped Topology
namespace LeanPF.Wu

/-- Reference-cell integral. The primitive works also when both endpoints coincide. -/
theorem p1_compliance (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s : ℝ => 1 / ((1-s)*a+s*b)^2) volume 0 1 ∧
    (∫ s in (0 : ℝ)..1, 1 / ((1-s)*a+s*b)^2) = 1 / (a*b) := by
  have hp : ∀ s ∈ uIcc (0 : ℝ) 1, 0 < (1-s)*a+s*b := by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h|h
    · rw [← h]
      simpa
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) ha.le) (mul_pos h hb)
  have hi : IntervalIntegrable (fun s : ℝ => 1 / ((1-s)*a+s*b)^2) volume 0 1 :=
    ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun s hs => (sq_pos_of_pos (hp s hs)).ne'))
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun u => u / (a * ((1-u)*a+u*b))) (1 / ((1-s)*a+s*b)^2) s := by
    intro s hs
    have hs' := hp s hs
    have h := hasDerivAt_id' s
    have g := (((h.const_sub 1).mul_const a).add (h.mul_const b)).const_mul a
    have der := h.div g (mul_pos ha hs').ne'
    change HasDerivAt (fun u => u / (a*((1-u)*a+u*b)))
      ((1*(a*((1-s)*a+s*b))-s*(a*((-1)*a+1*b)))/(a*((1-s)*a+s*b))^2) s at der
    rw [show (1*(a*((1-s)*a+s*b))-s*(a*((-1)*a+1*b)))/(a*((1-s)*a+s*b))^2 =
      1 / ((1-s)*a+s*b)^2 by field_simp; ring] at der
    exact der
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp

private theorem inv_antitone {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    AntitoneOn (invY z) (Icc 0 (π / 2)) := by
  intro u hu v hv huv
  have hc : cos v ≤ cos u :=
    antitoneOn_cos ⟨hu.1, by linarith [hu.2, pi_pos]⟩ ⟨hv.1, by linarith [hv.2, pi_pos]⟩ huv
  have hp : 0 ≤ cos v := cos_nonneg_of_mem_Icc ⟨by linarith [hv.1, pi_pos], hv.2⟩
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (opening_denom_pos z u hz))
    (Real.sqrt_le_sqrt (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hc 2) (by nlinarith)) _))

private theorem inv_sq {z : ℝ} (hz : 0 < z) (t : ℝ) :
    kernel z t = invY z t ^ 2 - 1 := by
  have hd := opening_denom_pos z t hz
  unfold kernel invY
  rw [div_pow, Real.sq_sqrt hd.le]
  field_simp
  ring

private theorem cell_error {z : ℝ} (hz : 0 < z) (hz1 : z < 1)
    {N i : ℕ} (hi : i < N) :
    |mesh N * cell N i z - ∫ t in node N i..node N (i+1), z * kernel z t| ≤
      mesh N * (z * kernel z (node N i) - z * kernel z (node N (i+1))) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have hm : 0 < mesh N := div_pos (half_pos pi_pos) hN
  have hs : node N (i+1) - node N i = mesh N := by unfold node; push_cast; ring
  have hab : node N i ≤ node N (i+1) := by linarith
  have ha : 0 ≤ node N i := mul_nonneg (Nat.cast_nonneg i) hm.le
  have hb : node N (i+1) ≤ π / 2 := by
    unfold node
    calc
      _ ≤ (N : ℝ) * mesh N := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hm.le
      _ = π / 2 := by unfold mesh; field_simp
  have left : node N i ∈ Icc (0 : ℝ) (π / 2) := ⟨ha,hab.trans hb⟩
  have right : node N (i+1) ∈ Icc (0 : ℝ) (π / 2) := ⟨ha.trans hab,hb⟩
  have ip : ∀ t, 0 ≤ invY z t := fun t => one_div_nonneg.mpr (Real.sqrt_nonneg _)
  have h := inv_antitone hz hz1
  have mono : AntitoneOn (fun t => z * kernel z t) (Icc 0 (π / 2)) := by
    intro u hu v hv huv
    simp only [inv_sq hz]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (pow_le_pow_left₀ (ip v) (h hu hv huv) 2) _) hz.le
  have cont : Continuous (fun t => z * kernel z t) := continuous_const.mul (kernel_continuous hz)
  have lo := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => z * kernel z
      (node N (i+1)))
    hab intervalIntegrable_const (cont.intervalIntegrable _ _)
    (fun _ ht => mono ⟨ha.trans ht.1, ht.2.trans hb⟩ right ht.2)
  have up := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => z * kernel z (node N i))
    hab (cont.intervalIntegrable _ _) intervalIntegrable_const
    (fun _ ht => mono left ⟨ha.trans ht.1, ht.2.trans hb⟩ ht.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, hs] at lo up
  have hc := h left right hab
  have hlo : mesh N * (z * kernel z (node N (i+1))) ≤ mesh N * cell N i z := by
    rw [inv_sq hz, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_right hc (ip _)) _) hz.le) hm.le
  have hup : mesh N * cell N i z ≤ mesh N * (z * kernel z (node N i)) := by
    rw [inv_sq hz, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hc (ip _)) _) hz.le) hm.le
  rw [abs_le]
  constructor <;> linarith

/-- The bound is pointwise in z. In particular it deteriorates as z tends to zero. -/
theorem sampled_error (z : ℝ) (hz : 0 < z) (hz1 : z < 1) (N : ℕ) (hN : 0 < N) :
    |sampled N z - (1-z)| ≤ (1/z-z) / (N:ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have half := half_pos pi_pos
  have h0 : node N 0 = 0 := by simp [node]
  have hT : node N N = π / 2 := by unfold node mesh; field_simp
  have cont : Continuous (fun t => z * kernel z t) := continuous_const.mul (kernel_continuous hz)
  let F := fun i => z * kernel z (node N i)
  have htel : ∑ i ∈ Finset.range N, (F i - F (i+1)) = 1/z-z := by
    have swap := Finset.sum_range_sub F N
    rw [Finset.sum_sub_distrib] at swap ⊢
    rw [← neg_sub, swap, neg_sub]
    unfold F
    rw [h0,hT,inv_sq hz,inv_sq hz]
    simp [invY, Real.sqrt_sq hz.le]
    field_simp
  let int := fun i => ∫ t in node N i..node N (i+1), z * kernel z t
  have hs : ∑ i ∈ Finset.range N, int i = π / 2 * (1-z) := by
    unfold int
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (a := node N) (n := N) (f := fun t => z * kernel z t) (μ := volume)
      (fun _ _ => cont.intervalIntegrable _ _), h0, hT,
      intervalIntegral.integral_const_mul]
    unfold kernel
    rw [opening_integral z hz]
    field_simp
  have h := (Finset.abs_sum_le_sum_abs
    (fun i => mesh N * cell N i z - int i) (Finset.range N)).trans
    (Finset.sum_le_sum (g := fun i => mesh N * (F i - F (i+1)))
      (fun _ hi => cell_error hz hz1 (Finset.mem_range.mp hi)))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs, htel] at h
  apply le_of_mul_le_mul_left _ half
  rw [← abs_of_pos half, ← abs_mul, abs_of_pos half]
  unfold sampled
  rw [show π / 2 * ((∑ i ∈ Finset.range N, cell N i z) / (N:ℝ) - (1-z)) =
      mesh N * (∑ i ∈ Finset.range N, cell N i z) - π / 2 * (1-z) by unfold mesh; ring,
      show π / 2 * ((1/z-z) / (N:ℝ)) = mesh N * (1/z-z) by unfold mesh; ring]
  exact h

/-- The exact P1 opening converges at each fixed positive residual integrity. -/
theorem sampled_tendsto (z : ℝ) (hz : 0 < z) (hz1 : z < 1) :
    Tendsto (fun N : ℕ => sampled N z) atTop (𝓝 (1-z)) := by
  have h : Tendsto (fun N : ℕ => (1/z-z) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := 1-z)).sub h
  have hu := (tendsto_const_nhds (x := 1-z)).add h
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    linarith [(abs_le.mp (sampled_error z hz hz1 N hN)).1]
  · filter_upwards [eventually_gt_atTop 0] with N hN
    linarith [(abs_le.mp (sampled_error z hz hz1 N hN)).2]

end LeanPF.Wu
