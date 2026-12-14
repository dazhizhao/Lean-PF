module

public import LeanPF.Wu2018.Calibration

/-!
# A fixed-displacement comparison against arbitrary AC competitors

The normalized parameter l is the physical half-length divided by the
characteristic length. The coordinate of integration is measured in phase-field lengths.
The bound holds without restrictions on z. The equilibrium witness requires
0 < z < 1 and a rod containing the whole damage band.
The comparison requires intact end values and the linear associated compliance.
-/

@[expose] public section
namespace LeanPF.Wu

open Set Real MeasureTheory

/-- Exact remainder after minimizing the calibrated scalar energy at fixed displacement. -/
theorem scalar_gap {l z X U : ℝ} (hl : 0 < l) (hx : 0 ≤ X) (hu : U = 1 - (1 - l) * z) :
    0 < 1 - (1 - l) / (1 + X) ∧
    X / (1 + X) + U ^ 2 / (l + X) - (1 - z + U * z) =
      (1 - l) * (z - 1 / (1 + X)) ^ 2 / (1 - (1 - l) / (1 + X)) := by
  have h1 : 0 < 1 + X := by linarith
  have h2 : 0 < l + X := by linarith
  have h : 1 - (1 - l) / (1 + X) = (l + X) / (1 + X) := by field_simp; ring
  rw [h, hu]
  refine ⟨div_pos h2 h1, ?_⟩
  field_simp
  ring

/-- Global gap for a positive-integrity AC path of finite Dirichlet energy.
No symmetry, active damage equation, or restriction on the number of minima is needed. -/
theorem displacement_gap_ac {l z U a b : ℝ} {y : ℝ → ℝ}
    (hl : 0 < l) (hu : U = 1 - (1 - l) * z)
    (hab : a ≤ b) (hy : ∀ x ∈ Icc a b, y x ∈ Ioc (0 : ℝ) 1)
    (ha : y a = 1) (hb : y b = 1) (hd : AbsolutelyContinuousOnInterval y a b)
    (hv : IntervalIntegrable (fun x => deriv y x ^ 2) volume a b) :
    let X := crackCompliance y a b
    (1 - l) * (z - 1 / (1 + X)) ^ 2 / (1 - (1 - l) / (1 + X)) ≤
      crackSurface y a b + U ^ 2 / (l + X) - (1 - z + U * z) := by
  obtain ⟨hx, hS⟩ := intact_rod_bound_ac hab hy ha hb hd hv
  dsimp only
  rw [← (scalar_gap hl hx hu).2]
  linarith only [hS]

/-- For short and critical rods the stationary branch realizes a global lower bound. -/
theorem displacement_bound_ac {l z U a b : ℝ} {y : ℝ → ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1) (hu : U = 1 - (1 - l) * z)
    (hab : a ≤ b) (hy : ∀ x ∈ Icc a b, y x ∈ Ioc (0 : ℝ) 1)
    (ha : y a = 1) (hb : y b = 1) (hd : AbsolutelyContinuousOnInterval y a b)
    (hv : IntervalIntegrable (fun x => deriv y x ^ 2) volume a b) :
    1 - z + U * z ≤ crackSurface y a b + U ^ 2 / (l + crackCompliance y a b) := by
  have hx := (intact_rod_bound_ac hab hy ha hb hd hv).1
  exact sub_nonneg.mp ((div_nonneg (mul_nonneg (sub_nonneg.mpr hl1) (sq_nonneg _))
    (scalar_gap hl hx hu).1.le).trans (displacement_gap_ac hl hu hab hy ha hb hd hv))

/-- The same comparison extends to paths that attain zero integrity.
Only nonnegativity of their elastic energy is used, with no quotient evaluated at zero. -/
theorem displacement_global_ac {l z U a b E : ℝ} {y : ℝ → ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1) (hu : U = 1 - (1 - l) * z)
    (hab : a ≤ b) (hy : ∀ x ∈ Icc a b, y x ∈ Icc (0 : ℝ) 1)
    (ha : y a = 1) (hb : y b = 1) (hd : AbsolutelyContinuousOnInterval y a b)
    (hv : IntervalIntegrable (fun x => deriv y x ^ 2) volume a b)
    (he : 0 ≤ E) (hel : (∀ x ∈ Icc a b, 0 < y x) →
      U ^ 2 / (l + crackCompliance y a b) ≤ E) :
    1 - z + U * z ≤ crackSurface y a b + E := by
  by_cases h : ∀ x ∈ Icc a b, 0 < y x
  · have hbound := displacement_bound_ac hl hl1 hu hab
      (fun x hx => ⟨h x hx, (hy x hx).2⟩) ha hb hd hv
    linarith [hel h]
  push Not at h
  obtain ⟨c, hc, hzero⟩ := h
  have hS := (separated_rod_bound_ac hc hy ha hb (le_antisymm hzero (hy c hc).1) hd hv).2
  rw [hu]
  linarith only [hS, he, mul_nonneg (sub_nonneg.mpr hl1) (sq_nonneg z)]

private theorem compact_area {B : ℝ} {F G : ℝ → ℝ} (hB : π / 2 ≤ B)
    (hc : Continuous F) (he : ∀ t, F (-t) = F t)
    (hi : ∀ t ∈ Icc (0 : ℝ) (π / 2), F t = G t)
    (ho : ∀ t : ℝ, π / 2 < t → F t = 0) :
    (∫ t in -B..B, F t) = 2 * ∫ t in (0 : ℝ)..π / 2, G t := by
  have hsym : (∫ t in -B..0, F t) = ∫ t in (0 : ℝ)..B, F t := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := B) F
    rw [neg_zero] at h
    simpa only [he] using h.symm
  have hz : (∫ t in π / 2..B, F t) = 0 := by
    rw [intervalIntegral.integral_of_le hB]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun t ht => ho t ht.1)
  have hin : (∫ t in (0 : ℝ)..π / 2, F t) = ∫ t in (0 : ℝ)..π / 2, G t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le Real.pi_div_two_pos.le]
    exact fun t ht => hi t ht
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-B) 0) (hc.intervalIntegrable _ B), hsym,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (π / 2)) (hc.intervalIntegrable _ B), hz, hin]
  ring

/-- Symmetric intact exterior with the analytic damage band at the center. -/
noncomputable def equilibriumY (z t : ℝ) := 1 - bandProfile z t

theorem equilibriumY_range {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    equilibriumY z t ∈ Ioc (0 : ℝ) 1 := by
  unfold equilibriumY bandProfile
  split
  · exact ⟨sub_pos.mpr (profile_lt_one hz.1 hz.2.le _),
      sub_le_self _ (profile_mem_Icc hz.1.le hz.2.le _).1⟩
  · simp

theorem equilibriumY_regularity {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    Differentiable ℝ (equilibriumY z) ∧ Continuous (deriv (equilibriumY z)) := by
  obtain ⟨hd,hc⟩ := bandProfile_C1 hz.1 hz.2.le
  have h : deriv (equilibriumY z) = fun t => -deriv (bandProfile z) t :=
    funext fun t => ((hd t).hasDerivAt.const_sub 1).deriv
  rw [h]
  exact ⟨fun t => ((hd t).hasDerivAt.const_sub 1).differentiableAt, hc.neg⟩

/-- Exact evaluation on any symmetric domain containing the band. -/
theorem equilibriumY_cost {z B : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hB : π / 2 ≤ B) :
    equilibriumY z (-B) = 1 ∧ equilibriumY z B = 1 ∧
    crackSurface (equilibriumY z) (-B) B = 1 - z ∧
    crackCompliance (equilibriumY z) (-B) B = 1 / z - 1 := by
  have he (x : ℝ) : equilibriumY z (-x) = equilibriumY z x := by
    simp [equilibriumY, bandProfile, profile_even]
  have hd (x : ℝ) : deriv (equilibriumY z) x =
      -(if |x| ≤ π / 2 then deriv (profile z) x else 0) :=
    ((bandProfile_hasDerivAt hz.1 hz.2.le x).const_sub 1).deriv
  have ho (x : ℝ) (hx : π / 2 < x) : equilibriumY z x = 1 := by
    simp [equilibriumY, bandProfile, not_le.mpr (hx.trans_le (le_abs_self _))]
  have hi (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (π / 2)) :
      equilibriumY z x = 1 - profile z x := by
    simp [equilibriumY, bandProfile, abs_of_nonneg hx.1, hx.2]
  have hB' : equilibriumY z B = 1 := by
    rcases hB.eq_or_lt with h|h
    · rw [← h, hi _ (right_mem_Icc.mpr Real.pi_div_two_pos.le), profile_tip, sub_zero]
    exact ho _ h
  obtain ⟨hy, hv⟩ := equilibriumY_regularity hz
  have hc := hy.continuous
  refine ⟨(he _).trans hB', hB', ?_, ?_⟩
  · have hF : Continuous (fun x => 1 - equilibriumY z x ^ 2 + deriv (equilibriumY z) x ^ 2) :=
      (continuous_const.sub (hc.pow 2)).add (hv.pow 2)
    have eq := compact_area (G := fun t => α (profile z t) + deriv (profile z) t ^ 2)
      hB hF (by
        intro t
        simp only [he, hd, abs_neg, (profile_hasDerivAt hz.1 hz.2.le _).deriv,
          cos_neg, sin_neg, profile_even, mul_neg, neg_div, neg_sq]
        split <;> simp)
      (by
        intro t ht
        rw [hi _ ht, hd, abs_of_nonneg ht.1, ite_eq_left ht.2]
        unfold α
        ring)
      (by
        intro t ht
        rw [ho t ht, hd, ite_eq_right (not_le.mpr (ht.trans_le (le_abs_self _)))]
        norm_num)
    unfold crackSurface
    rw [eq, ← surface_integral hz.1.le hz.2.le]
    ring
  · have hF : Continuous (fun x => 1 / equilibriumY z x ^ 2 - 1) :=
      (continuous_const.div (hc.pow 2)
        (fun x => (sq_pos_of_pos (equilibriumY_range hz x).1).ne')).sub continuous_const
    have eq := compact_area (G := kernel z) hB hF (by intro x; rw [he])
      (by
        intro t ht
        rw [hi _ ht, profile_sq hz.1.le hz.2.le]
        have hden := opening_denom_pos z t hz.1
        unfold kernel
        field_simp
        ring)
      (by intro t ht; rw [ho t ht]; norm_num)
    have hπ := Real.pi_pos
    unfold crackCompliance
    rw [eq, show (∫ x in (0 : ℝ)..π / 2, kernel z x) = π / 2 * (1 / z - 1) from
      opening_integral z hz.1]
    field_simp

/-- Attainment by the analytic band, after elastic equilibration. -/
theorem equilibriumY_attains {z l B U : ℝ} (hl : 0 < l) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hB : π / 2 ≤ B) (hu : U = 1 - (1 - l) * z) :
    crackSurface (equilibriumY z) (-B) B +
      U ^ 2 / (l + crackCompliance (equilibriumY z) (-B) B) = 1 - z + U * z := by
  obtain ⟨_, _, hS, hX⟩ := equilibriumY_cost hz hB
  have h : 0 < l + (1 / z - 1) := add_pos_of_pos_of_nonneg hl
    (sub_nonneg.mpr ((le_div_iff₀ hz.1).mpr (by linarith [hz.2])))
  rw [hS, hX]
  have e : U = (l + (1 / z - 1)) * z := by
    rw [hu]
    have hz0 := hz.1
    field_simp
    ring
  rw [e]
  field_simp

/-- Local flexibility for positive integrity, in the coordinate t = x / b_phys. -/
noncomputable def localFlex (l a b u : ℝ) := l / (b - a) + (1 / u ^ 2 - 1) / π

/-- Continuous expression for the normalized stiffness, including its zero at full damage. -/
noncomputable def localStiff (l a b u : ℝ) :=
  u ^ 2 / (l / (b - a) * u ^ 2 + (1 - u ^ 2) / π)

/-- e is the derivative of the dimensionless displacement V = u f_t / (2 G_f). -/
noncomputable def elasticCost (l : ℝ) (e y : ℝ → ℝ) (a b : ℝ) :=
  ∫ t in a..b, localStiff l a b (y t) * e t ^ 2

theorem localStiff_zero (l a b : ℝ) : localStiff l a b 0 = 0 := by simp [localStiff]

private theorem stiff_denom_pos {l a b u : ℝ} (hl : 0 < l) (hab : a < b)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < l / (b - a) * u ^ 2 + (1 - u ^ 2) / π := by
  have hp := Real.pi_pos
  rcases hu.1.eq_or_lt with h|h
  · rw [← h]
    simp [hp]
  exact add_pos_of_pos_of_nonneg (mul_pos (div_pos hl (sub_pos.mpr hab)) (sq_pos_of_pos h))
    (div_nonneg (by nlinarith [hu.2]) hp.le)

theorem localStiff_continuousOn {l a b : ℝ} (hl : 0 < l) (hab : a < b) :
    ContinuousOn (localStiff l a b) (Icc (0 : ℝ) 1) := by
  exact (continuousOn_id.pow 2).div ((continuousOn_const.mul (continuousOn_id.pow 2)).add
    ((continuousOn_const.sub (continuousOn_id.pow 2)).div_const π))
    (fun _ hu => (stiff_denom_pos hl hab hu).ne')

theorem localFlex_pos {l a b u : ℝ} (hl : 0 < l) (hab : a < b)
    (hu : u ∈ Ioc (0 : ℝ) 1) : 0 < localFlex l a b u := by
  refine add_pos_of_pos_of_nonneg (div_pos hl (sub_pos.mpr hab)) (div_nonneg
    (sub_nonneg.mpr ((le_div_iff₀ (sq_pos_of_pos hu.1)).mpr ?_)) Real.pi_pos.le)
  nlinarith [hu.1,hu.2]

theorem localStiff_reciprocal {l a b u : ℝ} (hl : 0 < l) (hab : a < b)
    (hu : u ∈ Ioc (0 : ℝ) 1) : localStiff l a b u = 1 / localFlex l a b u := by
  apply (div_eq_div_iff (stiff_denom_pos hl hab ⟨hu.1.le, hu.2⟩).ne'
    (localFlex_pos hl hab hu).ne').mpr
  unfold localFlex
  have h := hu.1
  have h' := sub_pos.mpr hab
  have hp := Real.pi_pos
  field_simp

theorem localFlex_integral {l a b : ℝ} {y : ℝ → ℝ} (hab : a < b)
    (hy : ∀ x ∈ Icc a b, y x ∈ Ioc (0 : ℝ) 1) (hc : ContinuousOn y (Icc a b)) :
    IntervalIntegrable (fun t => localFlex l a b (y t)) volume a b ∧
      (∫ t in a..b, localFlex l a b (y t)) = l + crackCompliance y a b := by
  have hi : ContinuousOn (fun t => 1 / y t ^ 2 - 1) (Icc a b) :=
    (continuousOn_const.div (hc.pow 2) (fun x hx =>
      (sq_pos_of_pos (hy x hx).1).ne')).sub continuousOn_const
  have hj := (hi.intervalIntegrable_of_Icc (μ := volume) hab.le).div_const π
  refine ⟨intervalIntegrable_const.add hj, ?_⟩
  unfold localFlex crackCompliance
  rw [intervalIntegral.integral_add intervalIntegrable_const hj, intervalIntegral.integral_const,
    smul_eq_mul, mul_div_cancel₀ _ (sub_pos.mpr hab).ne', intervalIntegral.integral_div]

theorem elasticCost_integrable {l a b : ℝ} {y e : ℝ → ℝ}
    (hl : 0 < l) (hab : a < b) (hy : ∀ x ∈ Icc a b, y x ∈ Icc (0 : ℝ) 1)
    (hc : ContinuousOn y (Icc a b)) (he2 : IntervalIntegrable (fun x => e x ^ 2) volume a b) :
    IntervalIntegrable (fun x => localStiff l a b (y x) * e x ^ 2) volume a b := by
  apply he2.continuousOn_mul
  rw [uIcc_of_le hab.le]
  exact (localStiff_continuousOn hl hab).comp hc (fun _ hx => hy _ hx)

/-- Complementary energy estimate before minimizing over the damage field. -/
theorem elastic_lower_bound {l U a b : ℝ} {y e : ℝ → ℝ}
    (hl : 0 < l) (hab : a < b) (hy : ∀ x ∈ Icc a b, y x ∈ Ioc (0 : ℝ) 1)
    (hc : ContinuousOn y (Icc a b)) (he : IntervalIntegrable e volume a b)
    (he2 : IntervalIntegrable (fun x => e x ^ 2) volume a b) (heU : (∫ t in a..b, e t) = U) :
    U ^ 2 / (l + crackCompliance y a b) ≤ elasticCost l e y a b := by
  let q := U / (l + crackCompliance y a b)
  obtain ⟨hi, hI⟩ := localFlex_integral (l := l) hab hy hc
  have hp : 0 < l + crackCompliance y a b := by
    refine add_pos_of_pos_of_nonneg hl (div_nonneg
      (intervalIntegral.integral_nonneg hab.le fun t ht => sub_nonneg.mpr
        ((le_div_iff₀ (sq_pos_of_pos (hy t ht).1)).mpr ?_)) Real.pi_pos.le)
    nlinarith [(hy t ht).1,(hy t ht).2]
  calc
    _ = ∫ t in a..b, 2 * q * e t - q ^ 2 * localFlex l a b (y t) := by
      rw [intervalIntegral.integral_sub (he.const_mul _) (hi.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, heU, hI]
      unfold q
      field_simp
      ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hab.le ((he.const_mul _).sub (hi.const_mul _))
        (elasticCost_integrable hl hab (fun t ht => ⟨(hy t ht).1.le,(hy t ht).2⟩) hc he2)
      intro t ht
      rw [localStiff_reciprocal hl hab (hy t ht), one_div, ← div_eq_inv_mul,
        le_div_iff₀ (localFlex_pos hl hab (hy t ht))]
      linarith only [sq_nonneg (e t - q * localFlex l a b (y t))]

/-- Global comparison for the actual uncondensed energy. Both fields may vary.
At full damage the integrand uses zero stiffness and requires no compliance value. -/
theorem global_minimum_ac {l z U a b : ℝ} {y V : ℝ → ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1) (hu : U = 1 - (1 - l) * z)
    (hab : a < b) (hy : ∀ x ∈ Icc a b, y x ∈ Icc (0 : ℝ) 1)
    (ha : y a = 1) (hb : y b = 1) (hd : AbsolutelyContinuousOnInterval y a b)
    (hv : IntervalIntegrable (fun x => deriv y x ^ 2) volume a b)
    (hV : AbsolutelyContinuousOnInterval V a b)
    (he2 : IntervalIntegrable (fun x => deriv V x ^ 2) volume a b) (heU : V b - V a = U) :
    1 - z + U * z ≤ crackSurface y a b + elasticCost l (deriv V) y a b := by
  refine displacement_global_ac hl hl1 hu hab.le hy ha hb hd hv ?_ ?_
  · exact intervalIntegral.integral_nonneg hab.le fun t ht =>
      mul_nonneg (div_nonneg (sq_nonneg _) (stiff_denom_pos hl hab (hy t ht)).le) (sq_nonneg _)
  · intro h
    have hc : ContinuousOn y (Icc a b) := by
      simpa only [uIcc_of_le hab.le] using hd.continuousOn
    exact elastic_lower_bound hl hab (fun t ht => ⟨h t ht, (hy t ht).2⟩) hc
      hV.intervalIntegrable_deriv he2 (hV.integral_deriv_eq_sub.trans heU)

/-- Reconstruct the dimensionless displacement from the uniform normalized stress z.
The left grip is fixed. -/
noncomputable def equilibriumV (l z B t : ℝ) :=
  ∫ s in -B..t, z * localFlex l (-B) B (equilibriumY z s)

theorem equilibriumV_regularity {l z B : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    ContDiff ℝ 1 (equilibriumV l z B) ∧
    ∀ t, deriv (equilibriumV l z B) t = z * localFlex l (-B) B (equilibriumY z t) := by
  have hc := (equilibriumY_regularity hz).1.continuous
  have he : Continuous (fun s => z * localFlex l (-B) B (equilibriumY z s)) :=
    continuous_const.mul (continuous_const.add
      (((continuous_const.div (hc.pow 2) (fun s =>
        (sq_pos_of_pos (equilibriumY_range hz s).1).ne')).sub continuous_const).div_const π))
  have hd (t : ℝ) : HasDerivAt (equilibriumV l z B)
      (z * localFlex l (-B) B (equilibriumY z t)) t :=
    intervalIntegral.integral_hasDerivAt_right (he.intervalIntegrable _ _)
      he.aestronglyMeasurable.stronglyMeasurableAtFilter he.continuousAt
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩,
    fun t => (hd t).deriv⟩
  exact (funext (fun t => (hd t).deriv)).symm ▸ he

/-- Both fields meet the regularity, range and endpoint requirements. Their
uncondensed energy attains the bound whenever the band fits inside the rod. -/
theorem equilibrium_attains {l z B U : ℝ} (hl : 0 < l) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hB : π / 2 ≤ B) (hu : U = 1 - (1 - l) * z) :
    let y := equilibriumY z
    let V := equilibriumV l z B
    (∀ t ∈ Icc (-B) B, y t ∈ Icc (0 : ℝ) 1) ∧ y (-B) = 1 ∧ y B = 1 ∧
      AbsolutelyContinuousOnInterval y (-B) B ∧
      IntervalIntegrable (fun t => deriv y t ^ 2) volume (-B) B ∧
      AbsolutelyContinuousOnInterval V (-B) B ∧
      IntervalIntegrable (fun t => deriv V t ^ 2) volume (-B) B ∧
      V B - V (-B) = U ∧
      crackSurface y (-B) B + elasticCost l (deriv V) y (-B) B = 1 - z + U * z := by
  dsimp only
  have hb : -B < B := by linarith [Real.pi_div_two_pos]
  obtain ⟨ha,hb',hS,hX⟩ := equilibriumY_cost hz hB
  have hY := equilibriumY_regularity hz
  have hV := equilibriumV_regularity (l := l) (B := B) hz
  have hVac : AbsolutelyContinuousOnInterval (equilibriumV l z B) (-B) B :=
    hV.1.contDiffOn.absolutelyContinuousOnInterval
  have hU : equilibriumV l z B B - equilibriumV l z B (-B) = U := by
    have h := (localFlex_integral (l := l) hb (fun t _ => equilibriumY_range hz t)
      hY.1.continuous.continuousOn).2
    unfold equilibriumV
    rw [intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_const_mul, h, hX, hu]
    have hz0 := hz.1
    field_simp
    ring
  refine ⟨fun t _ => ⟨(equilibriumY_range hz t).1.le, (equilibriumY_range hz t).2⟩,
    ha,hb', (contDiff_one_iff_deriv.mpr hY).contDiffOn.absolutelyContinuousOnInterval,
    (hY.2.pow 2).intervalIntegrable _ _, hVac,
    ((contDiff_one_iff_deriv.mp hV.1).2.pow 2).intervalIntegrable _ _, hU, ?_⟩
  have hE : elasticCost l (deriv (equilibriumV l z B)) (equilibriumY z) (-B) B =
      ∫ t in -B..B, z * deriv (equilibriumV l z B) t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [hV.2, localStiff_reciprocal hl hb (equilibriumY_range hz t)]
    have hp := localFlex_pos hl hb (equilibriumY_range hz t)
    field_simp
  rw [hS, hE, intervalIntegral.integral_const_mul, hVac.integral_deriv_eq_sub, hU, mul_comm z U]

end LeanPF.Wu
