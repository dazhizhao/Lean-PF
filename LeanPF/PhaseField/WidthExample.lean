module

public import LeanPF.PhaseField.InverseExistence

/-!
# Endpoint comparison alone does not guarantee a non-shrinking band

The width need not be monotone between the two endpoints.
The characteristic function is r(y) = y²(1 + (1-y)²), with y = 1-d.
-/

@[expose] public section
namespace LeanPF.Wu.WidthExample
open Real Set MeasureTheory
open scoped Topology

noncomputable def A (y : ℝ) := 1 + (1 - y) ^ 2
noncomputable def r (y : ℝ) := y ^ 2 * A y
noncomputable def g (d : ℝ) := α d / r (1 - d)

/-- Secant in the squared integrity variable, extended at the origin. -/
noncomputable def q (y z : ℝ) :=
  if y + z = 0 then (2 : ℝ) else A y - z ^ 2 * (2 - y - z) / (y + z)

theorem q_lower {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : 7 / 8 ≤ q y z := by
  unfold q
  split
  · norm_num
  next h =>
    have hp := lt_of_le_of_ne (add_nonneg hy hz) (Ne.symm h)
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [sub_mul, div_mul_cancel₀ _ h]
    unfold A
    rcases le_total 1 (y + z) with h1|h1
    · linarith only [mul_nonneg hp.le (sq_nonneg (y + z - 3 / 2)),
        mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (y - z))]
    · linarith only [hp, mul_nonneg hp.le (sq_nonneg (1 - y - z)),
        mul_nonneg (mul_nonneg hy hz) (sub_nonneg.mpr h1)]

theorem q_secant {y z : ℝ} (hs : 0 < y + z) :
    r y - r z = (y ^ 2 - z ^ 2) * q y z := by
  rw [q, ite_eq_right hs.ne']
  unfold r A
  field_simp
  ring

theorem r_strict : StrictMonoOn r (Ici 0) := by
  intro z hz y hy hzy
  have hz' : 0 ≤ z := hz
  rw [← sub_pos, q_secant (by linarith)]
  exact mul_pos (by nlinarith) (by linarith [q_lower (show 0 ≤ y from hy) hz'])

noncomputable def R (z s : ℝ) :=
  Real.sqrt (A (1 - profile z s) / q (1 - profile z s) z)

noncomputable def width (z : ℝ) := ∫ s in (0 : ℝ)..π / 2, R z s

private theorem y_bounds {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    1 - profile z s ∈ Icc z 1 := by
  have h := profile_mem_Icc hz.1 hz.2 s
  exact ⟨by linarith [h.2], sub_le_self _ h.1⟩

theorem R_zero (s : ℝ) : R 0 s = 1 := by
  have he (y : ℝ) : q y 0 = A y := by
    unfold q
    split
    next h => rw [show y = 0 by linarith]; norm_num [A]
    · simp
  unfold R
  rw [he, div_self (show A _ ≠ 0 by unfold A; positivity), Real.sqrt_one]

theorem R_one (s : ℝ) : R 1 s = 1 := by
  norm_num [R, profile, A, q]

private theorem R_continuousAt {z s : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)
    (hs : 0 < 1 - profile z s + z) :
    ContinuousAt (fun p : ℝ × ℝ => R p.1 p.2) (z, s) := by
  let y (p : ℝ × ℝ) := 1 - profile p.1 p.2
  have hy : Continuous y := by unfold y profile; fun_prop
  have hne : y (z, s) + (z, s).1 ≠ 0 := hs.ne'
  have hq : ContinuousAt (fun p => q (y p) p.1) (z, s) := by
    have hh : ContinuousAt
        (fun p : ℝ × ℝ => A (y p) - p.1 ^ 2 * (2 - y p - p.1) / (y p + p.1)) (z, s) := by
      unfold A
      fun_prop (disch := assumption)
    apply hh.congr
    filter_upwards [(hy.add continuous_fst).continuousAt.eventually_ne hne] with p hp
    change y p + p.1 ≠ 0 at hp
    simp [q, hp]
  have hpos : 0 < q (y (z,s)) z := by
    have h := q_lower (hz.1.trans (y_bounds hz s).1) hz.1
    change 0 < q (1 - profile z s) z
    linarith
  have ha : Continuous (fun p => A (y p)) := by unfold A; fun_prop
  exact (ha.continuousAt.div hq hpos.ne').sqrt

theorem R_continuous {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : Continuous (R z) := by
  rcases hz.1.eq_or_lt with e|e
  · rw [← e, show R 0 = fun _ => 1 from funext R_zero]
    exact continuous_const
  apply continuous_iff_continuousAt.mpr
  intro s
  exact (R_continuousAt hz (s := s) (by linarith [(y_bounds hz s).1])).comp
    (continuousAt_const.prodMk_nhds continuousAt_id)

theorem width_endpoints : width 0 = π / 2 ∧ width 1 = π / 2 := by
  simp [width, R_zero, R_one]

theorem R_gt_one {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (s : ℝ) : 1 < R z s := by
  have hh := y_bounds (Ioo_subset_Icc_self hz) s
  have hn := hz.1.trans_le hh.1
  have hq := q_lower hn.le hz.1.le
  have h : 1 < A (1 - profile z s) / q (1 - profile z s) z := by
    rw [one_lt_div (by linarith), q, ite_eq_right (add_pos hn hz.1).ne']
    exact sub_lt_self _ (div_pos (mul_pos (sq_pos_of_pos hz.1)
      (by linarith [hh.2, hz.2])) (add_pos hn hz.1))
  simpa only [Real.sqrt_one, R] using Real.sqrt_lt_sqrt zero_le_one h

theorem width_gt {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : π / 2 < width z := by
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => 1) Real.pi_div_two_pos continuousOn_const
    (R_continuous (Ioo_subset_Icc_self hz)).continuousOn
    (fun s _ => (R_gt_one hz s).le)
    ⟨0, left_mem_Icc.mpr Real.pi_div_two_pos.le, R_gt_one hz 0⟩
  simpa [width] using h

theorem width_continuous : ContinuousOn width (Icc 0 1) := by
  unfold width
  simp_rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
  apply continuousOn_of_dominated (F := R) (bound := fun _ => (2 : ℝ))
  · exact fun _ hz => (R_continuous hz).aestronglyMeasurable
  · intro z hz
    apply Filter.Eventually.of_forall
    intro s
    have hy := y_bounds hz s
    have h0 := hz.1.trans hy.1
    have hq := q_lower h0 hz.1
    rw [Real.norm_eq_abs, R, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, (div_le_iff₀ (by linarith)).mpr ?_⟩
    unfold A
    nlinarith [hy.2]
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    intro z hz
    have hpos : 0 < 1 - profile z s + z := by
      rcases hz.1.eq_or_lt with e|e
      · rw [← e, profile_full, sub_sub_cancel, add_zero]
        exact abs_pos.mpr (sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, pi_pos])).ne'
      exact add_pos (e.trans_le (y_bounds hz s).1) e
    exact ((R_continuousAt hz hpos).comp (f := fun x : ℝ => (x,s))
      (show ContinuousAt (fun x : ℝ => (x,s)) z from
        continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt

private theorem A_pos (y : ℝ) : 0 < A y := by unfold A; positivity

/-- The original inverse law is regular throughout the open interval. -/
theorem radicand_pos {z d : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hd : d ∈ Ioo (0 : ℝ) (1 - z)) : 0 < α d - r z * g d := by
  have he : z < 1 - d := by linarith [hd.2]
  have hp : 0 < 1 - d := hz.1.trans he
  have hr := r_strict (show z ∈ Ici 0 from hz.1.le) (show 1 - d ∈ Ici 0 from hp.le) he
  have hrp : 0 < r (1 - d) := mul_pos (sq_pos_of_pos hp) (A_pos _)
  have ha : 0 < α d := by unfold α; nlinarith [hd.1]
  rw [g, ← mul_div_assoc, sub_pos, div_lt_iff₀ hrp, mul_comm]
  exact mul_lt_mul_of_pos_left hr ha

private theorem ratio_eq (d z : ℝ) (hz : 0 < z) (he : z < 1 - d) :
    (α d - r z * g d) * (A (1 - d) / q (1 - d) z) =
      α d * (1 - z ^ 2 / (1 - d) ^ 2) := by
  have hy := hz.trans he
  have hq : 0 < q (1 - d) z := by linarith [q_lower hy.le hz.le]
  have ha := A_pos (1 - d)
  have hr : r z = r (1 - d) - ((1 - d) ^ 2 - z ^ 2) * q (1 - d) z := by
    linarith only [q_secant (add_pos hy hz)]
  rw [hr, g, r]
  field_simp
  ring

private theorem width_slope_neg {z s : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) (π / 2)) : deriv (profile z) s < 0 := by
  have hs' := sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos])
  have hc : 0 < cos s := cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
  have h : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  rw [(profile_hasDerivAt hz.1 hz.2.le _).deriv]
  apply div_neg_of_neg_of_pos _ (sub_pos.mpr (profile_lt_one hz.1 hz.2.le s))
  rw [neg_mul, neg_mul]
  exact neg_lt_zero.mpr (by positivity)

private theorem pullback {z s : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) (π / 2)) :
    density α g (r z) (profile z s) * deriv (profile z) s = -R z s := by
  have hs' := sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos])
  have hc : 0 < cos s := cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
  have hβ : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have ha : 0 < α (profile z s) := by
    rw [profile_alpha hz.1.le hz.2.le]
    positivity
  have hy := sub_pos.mpr (profile_lt_one hz.1 hz.2.le s)
  have hsq : (1 - profile z s) ^ 2 = z ^ 2 + (1 - z ^ 2) * sin s ^ 2 := by
    rw [profile_sq hz.1.le hz.2.le, show sin s ^ 2 = 1 - cos s ^ 2 by
      linarith [sin_sq_add_cos_sq s]]
    ring
  have hd : profile z s ∈ Ioo (0 : ℝ) (1 - z) := by
    constructor
    · unfold α at ha
      nlinarith
    · nlinarith [hz.1, mul_pos hβ (sq_pos_of_pos hs')]
  have hr := radicand_pos hz hd
  have he : z < 1 - profile z s := by linarith [hd.2]
  have hq : 0 < q (1 - profile z s) z := by
    linarith [q_lower (hz.1.trans he).le hz.1.le]
  have hn := width_slope_neg hz hs
  rw [density, R, ← neg_eq_iff_eq_neg]
  apply (sq_eq_sq₀ (neg_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn.le)) (Real.sqrt_nonneg _)).mp
  rw [neg_sq, mul_pow, div_pow, one_pow, Real.sq_sqrt hr.le,
    Real.sq_sqrt (div_nonneg (A_pos _).le hq.le), profile_first_integral hz.1 hz.2.le,
    ← ratio_eq _ z hz.1 he, ← mul_assoc, one_div_mul_cancel hr.ne', one_mul]

/-- Exact change of variables with integrability of the untransformed density. -/
theorem width_change {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (density α g (r z)) volume 0 (1 - z) ∧
    (∫ d in (0 : ℝ)..1 - z, density α g (r z) d) = width z := by
  have hπ := Real.pi_div_two_pos.le
  have hf : Continuous (profile z) :=
    continuous_iff_continuousAt.mpr fun x => (profile_hasDerivAt hz.1 hz.2.le x).continuousAt
  have hd : ∀ s ∈ Ioo (min 0 (π / 2)) (max 0 (π / 2)),
      HasDerivAt (profile z) (deriv (profile z) s) s :=
    fun s _ => (profile_hasDerivAt hz.1 hz.2.le s).differentiableAt.hasDerivAt
  have hn : ∀ s ∈ Ioo (min 0 (π / 2)) (max 0 (π / 2)), deriv (profile z) s ≤ 0 := by
    rw [min_eq_left hπ, max_eq_right hπ]
    exact fun _ hs => (width_slope_neg hz hs).le
  have eq : EqOn (fun s => (density α g (r z) ∘ profile z) s * deriv (profile z) s)
      (fun s => -R z s) (Ioo 0 (π / 2)) :=
    fun _ hs => pullback hz hs
  have hi := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos
    (g := density α g (r z)) hf.continuousOn hd hn
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := density α g (r z)) hf.continuousOn hd hn
  rw [profile_center hz.1.le, profile_tip] at hi he
  constructor
  · apply IntervalIntegrable.symm
    apply hi.mp
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hπ]
    exact ((R_continuous ⟨hz.1.le, hz.2.le⟩).neg.continuousOn.integrableOn_Icc
      |>.mono_set Ioo_subset_Icc_self).congr_fun eq.symm measurableSet_Ioo
  · rw [intervalIntegral.integral_congr_Ioo_of_le hπ eq, intervalIntegral.integral_neg] at he
    rw [intervalIntegral.integral_symm, ← he, neg_neg]
    rfl

/-- Equal endpoint widths coexist with a strictly shrinking pair of partial states. -/
theorem shrinking_pair :
    ∃ z ∈ Ioo (0 : ℝ) 1, z < 1 / 2 ∧ width z < width (1 / 2) := by
  have h : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hw : width 0 < width (1 / 2) := width_endpoints.1.trans_lt (width_gt h)
  obtain ⟨w, hw0, hw1⟩ := exists_between hw
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc h.1.le
    (width_continuous.mono (Icc_subset_Icc_right h.2.le)) ⟨hw0.le, hw1.le⟩
  have h0 := lt_of_le_of_ne hz.1 (by intro e; rw [← e] at he; exact hw0.ne he)
  have h1 := lt_of_le_of_ne hz.2 (by intro e; rw [e] at he; exact hw1.ne he.symm)
  exact ⟨z, ⟨h0, h1.trans h.2⟩, h1, he.trans_lt hw1⟩

/-- Both widths in the example are realized by actual inverse fields. -/
theorem band_exists {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    ∃ u : ℝ → ℝ, InverseBand α g u (r z) (1 - z) (width z) ∧ Continuous u ∧
      (∀ x : ℝ, u (-x) = u x) ∧ u 0 = 1 - z ∧ (∀ x : ℝ, 0 < x → u x < 1 - z) := by
  obtain ⟨hi, he⟩ := width_change hz
  obtain ⟨_, u, h, hc, heven, h0, hs, _⟩ := inverseBand_exists (sub_pos.mpr hz.2) hi
    (fun _ hd => radicand_pos hz hd)
  rw [← he]
  exact ⟨u, h, hc, heven, h0, hs⟩

/-- The larger peak yields a smaller support and strict local healing,
even when the limiting widths at both endpoints agree. -/
theorem healing :
    ∃ (z : ℝ) (u v : ℝ → ℝ), z ∈ Ioo (0 : ℝ) (1 / 2) ∧
      InverseBand α g u (r (1 / 2)) (1 - 1 / 2) (width (1 / 2)) ∧
      InverseBand α g v (r z) (1 - z) (width z) ∧
      u 0 < v 0 ∧ width z < width (1 / 2) ∧ v (width z) < u (width z) := by
  obtain ⟨z, hz, hz1, hw⟩ := shrinking_pair
  obtain ⟨u, hu, _, _, hu0, _⟩ := band_exists (z := 1 / 2) (by constructor <;> norm_num)
  obtain ⟨v, hv, _, _, hv0, _⟩ := band_exists hz
  refine ⟨z, u, v, ⟨hz.1, hz1⟩, hu, hv, ?_, hw, ?_⟩
  · rw [hu0, hv0]
    linarith
  · have h := (hu.support _ hv.width).mpr hw
    exact lt_of_le_of_lt (not_lt.mp (fun e => lt_irrefl _ ((hv.support _ hv.width).mp e))) h

end LeanPF.Wu.WidthExample
