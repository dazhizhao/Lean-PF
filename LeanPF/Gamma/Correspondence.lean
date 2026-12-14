module

public import LeanPF.Gamma.Convergence

/-! # ACF I and the associated linear Wu model

Formula numbers refer to Alessi, Colasanto and Focardi, Part I,
arXiv:2507.12169v2. The scalar functions are specialized here. The comparison
uses no external Γ-convergence result.
-/

@[expose] public section

namespace LeanPF.Gamma
open Real Set MeasureTheory Filter
open scoped Topology

namespace ACF

noncomputable def ell (v : ℝ) := v ^ 2
noncomputable def Q (R r : ℝ) := R / π * (2 * r - r ^ 2)
noncomputable def potential (r : ℝ) := 4 * (2 * r - r ^ 2) / π ^ 2
noncomputable def phi (t : ℝ) := t / (1 + t)
noncomputable def eps (b : ℝ) := b / π
noncomputable def gamma (b R A : ℝ) := eps b * R / A

/-- (1.1) is evaluated only when the integrity is strictly below one. -/
noncomputable def base (R v : ℝ) := √(ell v / Q R (1 - v))

/-- The rational regularization (1.3), including its value one at full integrity. -/
noncomputable def regular (R γ v : ℝ) := √(γ * ell v / (γ * ell v + Q R (1 - v)))

/-- (1.7) and (1.13) use the explicit extension φ(∞)=1. -/
noncomputable def degradation (R γ v : ℝ) :=
  if v = 1 then 1 else phi (γ * base R v ^ 2)

noncomputable def energyDensity (R ε γ : ℝ) (U v : ℝ → ℝ) (x : ℝ) :=
  degradation R γ (v x) * |deriv U x| ^ 2 +
    potential (1 - v x) / (4 * ε) + ε * |deriv v x| ^ 2

variable {E G b A R v γ : ℝ}

theorem Q_at_integrity (R v : ℝ) : Q R (1 - v) = R / π * (1 - v ^ 2) := by
  unfold Q
  ring

theorem potential_at_integrity (v : ℝ) : potential (1 - v) = 4 * (1 - v ^ 2) / π ^ 2 := by
  unfold potential
  ring

theorem Q_pos (hR : 0 < R) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : 0 < Q R r := by
  exact mul_pos (div_pos hR pi_pos) (by nlinarith [hr.1, hr.2])

theorem base_mono (hR : 0 < R) : MonotoneOn (base R) (Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have qy := Q_pos hR (show 1 - y ∈ Ioc (0 : ℝ) 1 from
    ⟨sub_pos.mpr hy.2, sub_le_self _ hy.1⟩)
  have hp := pow_le_pow_left₀ hx.1 hxy 2
  have hq : Q R (1 - y) ≤ Q R (1 - x) := by
    rw [Q_at_integrity, Q_at_integrity]
    exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hp) (by positivity)
  exact sqrt_le_sqrt (div_le_div₀ (sq_nonneg y) hp qy hq)

theorem endpoints (R γ : ℝ) : degradation R γ 0 = 0 ∧ degradation R γ 1 = 1 := by
  simp [degradation, base, ell, phi]

/-- The square of the regularized factor equals the extended coefficient,
including at zero and at one. -/
theorem regular_sq (hR : 0 < R) (hγ : 0 < γ) (hv : v ∈ Icc (0 : ℝ) 1) :
    regular R γ v ^ 2 = degradation R γ v := by
  rcases hv.2.eq_or_lt with h | h
  · subst v
    simp [regular, ell, Q, hγ.ne', (endpoints R γ).2]
  have hql := Q_pos hR (show 1 - v ∈ Ioc (0 : ℝ) 1 from
    ⟨sub_pos.mpr h, sub_le_self _ hv.1⟩)
  have he : 0 ≤ ell v := sq_nonneg _
  rw [regular, sq_sqrt (by positivity), degradation, ite_eq_right h.ne, phi, base,
    sq_sqrt (by positivity)]
  field_simp
  ring

theorem gamma_ratio (hb : 0 < b) (R A : ℝ) :
    gamma b R A / eps b = R / A := by
  unfold gamma eps
  field_simp

/-- Matching the calibration fixes the coefficient of the elastic term to the
ordinary scale ε. Changing A instead changes the ratio in (1.13). -/
theorem gamma_fixed (b : ℝ) (hR : 0 < R) : gamma b R R = eps b :=
  mul_div_cancel_right₀ _ hR.ne'

theorem degradation_eq_weight (hb : 0 < b) (hA : 0 < A) (hR : 0 < R)
    (hv : v ∈ Icc (0 : ℝ) 1) : degradation R (gamma b R A) v = weight b A v := by
  have hγ : 0 < gamma b R A := by unfold gamma eps; positivity
  have he : 0 ≤ ell v := sq_nonneg _
  have hq : 0 ≤ Q R (1 - v) := by
    rw [Q_at_integrity]
    exact mul_nonneg (by positivity) (by nlinarith [hv.1, hv.2])
  have h := denominator hb hA hv
  rw [← regular_sq hR hγ hv, regular, sq_sqrt (by positivity)]
  have hd : gamma b R A * ell v + Q R (1-v) =
      gamma b R A * (v ^ 2 + A / b * (1 - v ^ 2)) := by
    rw [Q_at_integrity, gamma, eps, ell]
    field_simp
  rw [hd, ell, weight]
  exact mul_div_mul_left _ _ hγ.ne'

/-- Pointwise energy in physical coordinates. The field need not be smooth:
the scalar-multiplication rule for the totalized derivative also holds off
the differentiability set. -/
theorem density_eq (hE : 0 < E) (hG : 0 < G) (hb : 0 < b) (hA : 0 < A)
    (hR : 0 < R) {u w : ℝ → ℝ} {x : ℝ} (hv : w x ∈ Icc (0 : ℝ) 1) :
    density E G b A u w x = G * energyDensity R (eps b) (gamma b R A)
      (fun t => √(E / (2*G)) * u t) w x := by
  rw [energyDensity, degradation_eq_weight hb hA hR hv, potential_at_integrity,
    deriv_const_mul_field, sq_abs, sq_abs, mul_pow, sq_sqrt (by positivity)]
  unfold density weight eps
  have hd := denominator hb hA hv
  field_simp
  ring

theorem energy_eq (hE : 0 < E) (hG : 0 < G) (hb : 0 < b) (hA : 0 < A)
    (hR : 0 < R) {u w : ℝ → ℝ} {a d : ℝ} (had : a < d) (h : Admissible a d u w) :
    (∫ x in a..d, density E G b A u w x) =
      G * ∫ x in a..d, energyDensity R (eps b) (gamma b R A)
        (fun t => √(E / (2*G)) * u t) w x := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le had.le]
  exact fun x hx => density_eq hE hG hb hA hR (h.range x hx)

/-- The strength parameter from (1.4) is the square root of a constant ratio. -/
theorem ratio_limit (hR : 0 < R) :
    Tendsto (fun t => √(potential t / Q R t)) (𝓝[>] (0 : ℝ)) (𝓝 (2 / √(π * R))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht1
  have h0 : 0 < t := ht
  have h1 : t < 1 := ht1
  have hq : 0 < 2 - t := by linarith
  have he : potential t / Q R t = (2 / √(π * R)) ^ 2 := by
    rw [div_pow, sq_sqrt (by positivity)]
    unfold potential Q
    rw [show 2 * t - t ^ 2 = t * (2 - t) by ring]
    field_simp
    norm_num
  rw [he, sqrt_sq (by positivity)]

theorem phi_at_infinity : Tendsto phi atTop (𝓝 1) := by
  have hh : Tendsto (fun t : ℝ => 1 / (1 + t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun t => show t ≤ 1 + t by linarith) tendsto_id)
  have h := hh.const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  unfold phi
  field_simp
  ring

theorem phi_at_origin : HasDerivAt phi 1 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  simpa using! (h.div (h.const_add 1) (by norm_num))

theorem phi_mono : MonotoneOn phi (Ici (0 : ℝ)) := by
  intro x hx y hy h
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  unfold phi
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem shape_hypotheses (hR : 0 < R) :
    Continuous ell ∧ Continuous (Q R) ∧ Continuous potential ∧ ell 1 = 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ell t ∧ 0 ≤ Q R t ∧ 0 ≤ potential t ∧
      (ell t = 0 ↔ t = 0) ∧ (Q R t = 0 ↔ t = 0) ∧ (potential t = 0 ↔ t = 0)) ∧
    MonotoneOn (Q R) (Icc 0 1) ∧ MonotoneOn potential (Icc 0 1) := by
  have hgeom {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
      (h : x ≤ y) : 2 * x - x ^ 2 ≤ 2 * y - y ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 2 - x - y by linarith [hx.2,hy.2])]
  refine ⟨by unfold ell; fun_prop, by unfold Q; fun_prop, by unfold potential; fun_prop,
    by simp [ell], ?_, ?_, ?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with h | h
    · simp [← h, ell, Q, potential]
    have hq := Q_pos hR (show t ∈ Ioc (0 : ℝ) 1 from ⟨h,ht.2⟩)
    have hw : 0 < potential t := by
      have := show 0 < 2 * t - t ^ 2 by nlinarith [ht.2]
      unfold potential
      positivity
    simp [ell, hq.ne', hw.ne', h.ne', hq.le, hw.le, sq_nonneg]
  · intro x hx y hy h
    exact mul_le_mul_of_nonneg_left (hgeom hx hy h) (by positivity)
  · intro x hx y hy h
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hgeom hx hy h) (by norm_num)) (sq_nonneg _)

theorem phi_domain :
    ContinuousOn phi (Ici 0) ∧ ∀ t ∈ Ici (0 : ℝ), 0 ≤ phi t ∧ (phi t = 0 ↔ t = 0) := by
  constructor
  · exact continuousOn_id.div (continuousOn_const.add continuousOn_id)
      (fun t ht => (add_pos_of_pos_of_nonneg one_pos ht).ne')
  intro t ht
  have h : 0 ≤ t := ht
  have hp : 0 < 1 + t := by positivity
  exact ⟨div_nonneg h hp.le, by simp [phi,hp.ne']⟩

theorem physical_strength (hE : 0 < E) (hG : 0 < G) (hR : 0 < R) :
    G * √(E / (2 * G)) * (2 / √(π * R)) = strength E G R := by
  have h : (G * √(E / (2 * G)) * (2 / √(π * R))) ^ 2 = 2 * E * G / (π * R) := by
    rw [mul_pow, mul_pow, div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    field_simp
  unfold strength
  rw [← h, sqrt_sq (by positivity)]

end ACF

/-- A first-order perturbation in the dimensionless length b/b₀. -/
noncomputable def correctedCoefficient (A b₀ b : ℝ) := A / b * (1 + b / b₀)

theorem corrected_scale {b : ℝ} (hb : 0 < b) (A b₀ : ℝ) :
    b * correctedCoefficient A b₀ b = A * (1 + b / b₀) := by
  unfold correctedCoefficient
  rw [← mul_assoc, mul_div_cancel₀ _ hb.ne']

theorem corrected_scale_strictMono {A b₀ : ℝ} (hA : 0 < A) (h₀ : 0 < b₀) :
    StrictMonoOn (fun b => b * correctedCoefficient A b₀ b) (Ioi 0) := by
  intro b hb c hc h
  dsimp only
  rw [corrected_scale hb, corrected_scale hc]
  exact mul_lt_mul_of_pos_left (by linarith [div_lt_div_of_pos_right h h₀]) hA

theorem corrected_scale_tendsto (A b₀ : ℝ) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (ht : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => b n * correctedCoefficient A b₀ (b n)) atTop (𝓝 A) := by
  have h := ((ht.div_const b₀).const_add 1).const_mul A
  rw [zero_div, add_zero, mul_one] at h
  exact h.congr (fun n => (corrected_scale (hb n) A b₀).symm)

theorem corrected_convergence {E G A b₀ L : ℝ} (hL : 0 < L) (hE : 0 < E)
    (hG : 0 < G) (hA : 0 < A) (h₀ : 0 < b₀)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop (𝓝 0)) :
    Converges (fun n => phase (L := L) E G (b n) (b n * correctedCoefficient A b₀ (b n)))
      (target E G A) := by
  refine positive_convergence hL hE hG hA hb ?_ ht (corrected_scale_tendsto A b₀ hb ht)
  intro n
  rw [corrected_scale (hb n)]
  have := hb n
  positivity

end LeanPF.Gamma
