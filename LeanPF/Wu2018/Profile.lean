module

public import LeanPF.Examples.PhaseField
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Normalized one-dimensional fracture band

The linear branch of Wu's associated model in the notation of W24 (4.33).
Here `z = 1 - d*` and `t = x / b`. The smooth interior formula is extended
periodically for differentiation only. The compact physical profile is `bandProfile`.
-/

@[expose] public section

namespace LeanPF.Wu

open Real

/-- Interior formula, before cutting off at the first zero. -/
noncomputable def profile (z t : ℝ) : ℝ :=
  1 - Real.sqrt (1 - (1 - z^2) * Real.cos t^2)

/-- The physical band is symmetrically truncated at the tips. -/
noncomputable def bandProfile (z t : ℝ) : ℝ :=
  if |t| ≤ π/2 then profile z t else 0

theorem profile_radicand {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (t : ℝ) :
    1 - (1 - z^2) * cos t^2 ∈ Set.Icc (z^2) 1 := by
  have h : 0 ≤ 1 - z^2 := by nlinarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left (cos_sq_le_one t) h]
  · exact sub_le_self _ (mul_nonneg h (sq_nonneg _))

theorem profile_mem_Icc {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (t : ℝ) :
    profile z t ∈ Set.Icc 0 (1-z) := by
  have h := profile_radicand hz hz1 t
  unfold profile
  constructor
  · exact sub_nonneg.mpr (by simpa using Real.sqrt_le_sqrt h.2)
  · exact sub_le_sub_left (by simpa [Real.sqrt_sq hz] using Real.sqrt_le_sqrt h.1) _

theorem profile_lt_one {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (t : ℝ) :
    profile z t < 1 :=
  lt_of_le_of_lt (profile_mem_Icc hz.le hz1 t).2 (sub_lt_self _ hz)

theorem profile_sq {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (t : ℝ) :
    (1 - profile z t)^2 = 1 - (1-z^2)*Real.cos t^2 := by
  unfold profile
  rw [sub_sub_cancel, Real.sq_sqrt ((sq_nonneg z).trans (profile_radicand hz hz1 t).1)]

theorem profile_alpha {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (t : ℝ) :
    α (profile z t) = (1-z^2)*Real.cos t^2 := by
  unfold α
  linarith only [profile_sq hz hz1 t]

theorem profile_center {z : ℝ} (hz : 0 ≤ z) : profile z 0 = 1-z := by
  simp [profile, Real.sqrt_sq hz]

theorem profile_tip (z : ℝ) : profile z (π/2) = 0 := by
  simp [profile]

theorem profile_even (z t : ℝ) : profile z (-t) = profile z t := by
  simp [profile]

/-- Pointwise irreversibility for fixed length, including both limiting profiles. -/
theorem bandProfile_order {z₁ z₂ : ℝ} (hz₂ : 0 ≤ z₂) (hle : z₂ ≤ z₁) (t : ℝ) :
    bandProfile z₁ t ≤ bandProfile z₂ t := by
  unfold bandProfile profile
  split
  · apply sub_le_sub_left
    apply Real.sqrt_le_sqrt
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (pow_le_pow_left₀ hz₂ hle 2) 1) (sq_nonneg _)) _
  · exact le_rfl

/-- The support is exact for positive peak damage, with no extra positivity assumption at z=0. -/
theorem bandProfile_pos_iff {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) (t : ℝ) :
    0 < bandProfile z t ↔ |t| < π/2 := by
  have inside : ∀ x : ℝ, |x| < π/2 → 0 < profile z x := by
    intro x hx
    have hc : 0 < cos x := Real.cos_pos_of_mem_Ioo (abs_lt.mp hx)
    have h : 0 < (1-z^2) * cos x^2 := mul_pos (by nlinarith) (sq_pos_of_pos hc)
    unfold profile
    exact sub_pos.mpr (by
      simpa using Real.sqrt_lt_sqrt ((sq_nonneg z).trans
        (profile_radicand hz hz1.le x).1) (sub_lt_self 1 h))
  rcases lt_trichotomy |t| (π/2) with ht|ht|ht
  · simp [bandProfile,ht.le,ht,inside t ht]
  · have he : profile z t = 0 := by
      have he' := profile_tip z
      rw [← ht] at he'
      rcases le_total 0 t with h|h
      · simpa [abs_of_nonneg h] using he'
      · simpa [abs_of_nonpos h,profile_even] using he'
    simp [bandProfile,ht,he]
  · simp [bandProfile,not_le.mpr ht,not_lt.mpr ht.le]

/-- The derivative is evaluated only where the square root is strictly positive. -/
theorem profile_hasDerivAt {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (t : ℝ) :
    HasDerivAt (profile z)
      (-(1-z^2)*cos t*sin t/(1-profile z t)) t := by
  have hr := (sq_pos_of_pos hz).trans_le (profile_radicand hz.le hz1 t).1
  have h := (((((Real.hasDerivAt_cos t).pow 2).const_mul (1-z^2)).const_sub 1).sqrt
    hr.ne').const_sub 1
  norm_num [Pi.pow_apply] at h
  unfold profile
  rw [sub_sub_cancel]
  convert h using 1
  ring

theorem profile_deriv_center {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    deriv (profile z) 0 = 0 := by
  rw [(profile_hasDerivAt hz hz1 _).deriv]
  simp

theorem profile_deriv_tip {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    deriv (profile z) (π/2) = 0 := by
  rw [(profile_hasDerivAt hz hz1 _).deriv]
  simp

/-- Direct verification of the normalized first integral along the candidate profile. -/
theorem profile_first_integral {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (t : ℝ) :
    (deriv (profile z) t)^2 = α (profile z t) * (1 - z^2/(1-profile z t)^2) := by
  have hne := (sub_pos.mpr (profile_lt_one hz hz1 t)).ne'
  rw [(profile_hasDerivAt hz hz1 _).deriv, profile_alpha hz.le hz1 t]
  field_simp
  rw [profile_sq hz.le hz1 t, show sin t ^ 2 = 1 - cos t ^ 2 by linarith [sin_sq_add_cos_sq t]]
  ring

private theorem profile_second_identity (z c s r : ℝ)
    (hr : r ≠ 0) (hr2 : r ^ 2 = 1 - (1 - z ^ 2) * c ^ 2) (hcs : s ^ 2 + c ^ 2 = 1) :
    ((-(1-z^2) * (-s) * s + -(1-z^2) * c * c) * r -
      -(1-z^2) * c * s * (- (-(1-z^2) * c * s / r))) / r^2 =
    r - z^2/r^3 := by
  field_simp
  rw [show r^4 = (r^2)^2 by ring, hr2, show s^2 = 1-c^2 by linarith]
  ring

/-- Direct second-order verification, without dividing by the slope at a turning point. -/
theorem profile_ode {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (t : ℝ) :
    HasDerivAt (deriv (profile z)) ((1-profile z t) - z^2/(1-profile z t)^3) t := by
  have hr := (sub_pos.mpr (profile_lt_one hz hz1 t)).ne'
  have hd := (((Real.hasDerivAt_cos t).const_mul (-(1-z^2))).mul
    (Real.hasDerivAt_sin t)).fun_div ((profile_hasDerivAt hz hz1 t).const_sub 1) hr
  have eq : deriv (profile z) =
      fun t => -(1-z^2) * cos t * sin t / (1-profile z t) :=
    funext fun t => (profile_hasDerivAt hz hz1 t).deriv
  rw [eq]
  exact hd.congr_deriv
    (profile_second_identity _ _ _ _ hr (profile_sq hz.le hz1 t) (sin_sq_add_cos_sq t))

/-- Phase-field balance without any prescribed form of the profile.
`v` is the slope, `k` the constant squared normalized stress. -/
def ActiveBalance (u v : ℝ → ℝ) (k T : ℝ) : Prop :=
  ContinuousOn u (Set.Icc 0 T) ∧ ContinuousOn v (Set.Icc 0 T) ∧
  (∀ t ∈ Set.Icc 0 T, u t < 1) ∧
  (∀ t ∈ Set.Ioo 0 T, HasDerivAt u (v t) t ∧
    HasDerivAt v ((1-u t) - k/(1-u t)^3) t) ∧
  u T = 0 ∧ v T = 0

/-- The explicit solution witnesses existence for all partial damage levels. -/
theorem profile_balance {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    ActiveBalance (profile z) (deriv (profile z)) (z^2) (π/2) := by
  refine ⟨fun t _ => (profile_hasDerivAt hz hz1 t).continuousAt.continuousWithinAt,
    fun t _ => (profile_ode hz hz1 t).continuousAt.continuousWithinAt,
    fun t _ => profile_lt_one hz hz1 t, ?_, profile_tip z, profile_deriv_tip hz hz1⟩
  intro t _
  exact ⟨by simpa only [(profile_hasDerivAt hz hz1 t).deriv] using profile_hasDerivAt hz hz1 t,
    profile_ode hz hz1 t⟩

/-- Integrate the active ODE using the zero value and slope at the tip. -/
theorem ActiveBalance.first_integral {u v : ℝ → ℝ} {k T : ℝ}
    (h : ActiveBalance u v k T) {x : ℝ} (hx : x ∈ Set.Icc 0 T) :
    (v x)^2 = α (u x) * (1-k/(1-u x)^2) := by
  obtain ⟨hu,hv,hr,hd,huT,hvT⟩ := h
  let H (t : ℝ) := (v t)^2 + (1-u t)^2 + k/(1-u t)^2
  have hne : ∀ t ∈ Set.Icc 0 T, 1-u t ≠ 0 := fun t ht => (sub_pos.mpr (hr t ht)).ne'
  have Hcont : ContinuousOn H (Set.Icc 0 T) :=
    ((hv.pow 2).add ((continuousOn_const.sub hu).pow 2)).add
      (continuousOn_const.div ((continuousOn_const.sub hu).pow 2)
        fun t ht => pow_ne_zero _ (hne t ht))
  have Hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt H 0 t := by
    intro t ht
    obtain ⟨du,dv⟩ := hd t ht
    have hn := hne t ⟨ht.1.le, ht.2.le⟩
    have dr := (du.const_sub 1).pow 2
    have dh := ((dv.pow 2).add dr).add
      ((hasDerivAt_const t k).fun_div dr (pow_ne_zero 2 hn))
    apply dh.congr_deriv
    norm_num [Pi.pow_apply]
    field_simp
    ring
  have Heq : H T = H x := by
    rcases hx.2.eq_or_lt with he|hlt
    · rw [he]
    obtain ⟨c,_,hc⟩ := exists_hasDerivAt_eq_slope H (fun _ => 0) hlt
      (Hcont.mono (Set.Icc_subset_Icc_left hx.1))
      (fun t ht => Hderiv t ⟨hx.1.trans_lt ht.1,ht.2⟩)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))
  have hn := hne x hx
  simp [H, huT, hvT] at Heq
  unfold α
  field_simp at Heq ⊢
  linarith only [Heq]

/-- A nonzero partial peak with vanishing slope fixes the stress coefficient. -/
theorem ActiveBalance.peak {u v : ℝ → ℝ} {k T : ℝ}
    (h : ActiveBalance u v k T) (hT : 0 ≤ T) (h0 : 0 < u 0) (hv : v 0 = 0) :
    k = (1-u 0)^2 := by
  have hi : 0 ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl,hT⟩
  have h1 := h.2.2.1 0 hi
  have he := h.first_integral hi
  have ha : 0 < α (u 0) := by unfold α; nlinarith
  rw [hv, zero_pow (by decide : 2 ≠ 0)] at he
  have hdiv := sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left ha.ne')
  exact (div_eq_one_iff_eq (pow_ne_zero 2 (sub_ne_zero.mpr h1.ne'))).mp hdiv.symm

/-- Uniqueness of the linear oscillator after subtracting the cosine solution. -/
private theorem oscillator_unique {Y P : ℝ → ℝ} {k T : ℝ}
    (hY : ContinuousOn Y (Set.Icc 0 T)) (hP : ContinuousOn P (Set.Icc 0 T))
    (hd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (P t) t ∧
      HasDerivAt P (2 + 2 * k - 4 * Y t) t)
    (hY0 : Y 0 = k) (hP0 : P 0 = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Y t = 1 - (1 - k) * cos t ^ 2 := by
  let F (x : ℝ) := 1 - (1 - k) * cos x ^ 2
  let G (x : ℝ) := 2 * (1 - k) * cos x * sin x
  have dF : ∀ x, HasDerivAt F (G x) x := by
    intro x
    have h := (((Real.hasDerivAt_cos x).pow 2).const_mul (1 - k)).const_sub 1
    apply h.congr_deriv
    unfold G
    norm_num
    ring
  have dG : ∀ x, HasDerivAt G (2 + 2 * k - 4 * F x) x := by
    intro x
    have h := ((Real.hasDerivAt_cos x).const_mul (2 * (1 - k))).mul (Real.hasDerivAt_sin x)
    apply h.congr_deriv
    unfold F
    change 2 * (1 - k) * (-sin x) * sin x + 2 * (1 - k) * cos x * cos x = _
    rw [mul_assoc, neg_mul, ← sq, show sin x ^ 2 = 1 - cos x ^ 2 by linarith [sin_sq_add_cos_sq x]]
    ring
  let E (x : ℝ) := 4 * (Y x - F x) ^ 2 + (P x - G x) ^ 2
  have hF : ContinuousOn F (Set.Icc 0 T) :=
    fun x _ => (dF x).continuousAt.continuousWithinAt
  have hG : ContinuousOn G (Set.Icc 0 T) :=
    fun x _ => (dG x).continuousAt.continuousWithinAt
  have hE : ContinuousOn E (Set.Icc 0 T) :=
    (continuousOn_const.mul ((hY.sub hF).pow 2)).add ((hP.sub hG).pow 2)
  have dE : ∀ x ∈ Set.Ioo 0 T, HasDerivAt E 0 x := by
    intro x hx
    obtain ⟨dy, dp⟩ := hd x hx
    have h := ((((dy.sub (dF x)).pow 2).const_mul 4)).add ((dp.sub (dG x)).pow 2)
    apply h.congr_deriv
    norm_num [Pi.sub_apply]
    ring
  have he : E t = E 0 := by
    rcases ht.1.eq_or_lt with e|e
    · rw [e]
    obtain ⟨x, _, hx⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) e
      (hE.mono (Set.Icc_subset_Icc_right ht.2))
      (fun x hx => dE x ⟨hx.1, hx.2.trans_le ht.2⟩)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hx.symm).resolve_right (sub_ne_zero.mpr e.ne'))
  have he0 : E 0 = 0 := by simp [E, F, G, hY0, hP0]
  rw [he0] at he
  unfold E at he
  change Y t = F t
  nlinarith only [he, sq_nonneg (P t - G t)]

/-- The active equation uniquely determines the interior profile on the given half interval.
The squared residual stiffness variable `Y = (1-u)^2` solves a linear oscillator. -/
theorem ActiveBalance.eq_profile {u v : ℝ → ℝ} {k T : ℝ}
    (h : ActiveBalance u v k T) (hT : 0 ≤ T) (h0 : 0 < u 0) (hv : v 0 = 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u t = profile (1 - u 0) t := by
  let Y (x : ℝ) := (1 - u x) ^ 2
  let P (x : ℝ) := -2 * (1 - u x) * v x
  have hc := continuousOn_const (c := (1 : ℝ)) |>.sub h.1
  have hY : ContinuousOn Y (Set.Icc 0 T) := hc.pow 2
  have hP : ContinuousOn P (Set.Icc 0 T) := (continuousOn_const.mul hc).mul h.2.1
  have hd : ∀ x ∈ Set.Ioo 0 T, HasDerivAt Y (P x) x ∧
      HasDerivAt P (2 + 2 * k - 4 * Y x) x := by
    intro x hx
    have hi : x ∈ Set.Icc (0 : ℝ) T := ⟨hx.1.le, hx.2.le⟩
    have hr := (sub_pos.mpr (h.2.2.1 x hi)).ne'
    obtain ⟨du,dv⟩ := h.2.2.2.1 x hx
    constructor
    · apply ((du.const_sub 1).pow 2).congr_deriv
      unfold P
      norm_num
    · apply (((du.const_sub 1).const_mul (-2)).mul dv).congr_deriv
      change -2 * (-v x) * v x + -2 * (1 - u x) * _ = _
      rw [mul_assoc, neg_mul (v x), ← sq, h.first_integral hi]
      unfold Y α
      field_simp
      ring
  have hk := h.peak hT h0 hv
  have he := oscillator_unique hY hP hd hk.symm (by simp [P, hv]) ht
  unfold profile
  rw [← hk, ← he]
  unfold Y
  rw [Real.sqrt_sq (sub_pos.mpr (h.2.2.1 t ht)).le]
  ring

/-- If the band ends at the first zero, its normalized half-width is fixed.
Without strict positivity on the interior, periodic continuation introduces extra zeros. -/
theorem ActiveBalance.width {u v : ℝ → ℝ} {k T : ℝ}
    (h : ActiveBalance u v k T) (hT : 0 ≤ T) (h0 : 0 < u 0) (hv : v 0 = 0)
    (hpos : ∀ x ∈ Set.Ico 0 T, 0 < u x) : T = π / 2 := by
  have hp : 0 < π / 2 := Real.pi_div_two_pos
  rcases lt_trichotomy T (π / 2) with ht|ht|ht
  · have h1 : u 0 < 1 := h.2.2.1 0 ⟨le_rfl, hT⟩
    have hp' := (bandProfile_pos_iff (sub_pos.mpr h1).le (sub_lt_self 1 h0) T).mpr
      (by rwa [abs_of_nonneg hT])
    rw [bandProfile, ite_eq_left (by rw [abs_of_nonneg hT]; exact ht.le),
      ← h.eq_profile hT h0 hv ⟨hT, le_rfl⟩, h.2.2.2.2.1] at hp'
    exact (lt_irrefl _ hp').elim
  · exact ht
  · have hmid := hpos (π / 2) ⟨hp.le, ht⟩
    rw [h.eq_profile hT h0 hv ⟨hp.le, ht.le⟩, profile_tip] at hmid
    exact (lt_irrefl _ hmid).elim

/-- Peak derivative at fixed position and length scale.
The squared cosine factor gives the spatial dependence. -/
theorem profile_peak_hasDerivAt {m : ℝ} (hm : 0 ≤ m) (hm1 : m < 1) (t : ℝ) :
    HasDerivAt (fun r => profile (1 - r) t)
      ((1 - m) * cos t ^ 2 / (1 - profile (1 - m) t)) m := by
  have hz := sub_pos.mpr hm1
  have hr := (sq_pos_of_pos hz).trans_le (profile_radicand hz.le (sub_le_self 1 hm) t).1
  have h := (((((((hasDerivAt_id' m).const_sub 1).pow 2).const_sub 1).mul_const
    (cos t ^ 2)).const_sub 1).sqrt hr.ne').const_sub 1
  norm_num [Pi.pow_apply] at h
  unfold profile
  rw [sub_sub_cancel]
  apply h.congr_deriv
  ring

/-- Nonnegativity and a sharp spatial upper bound for the peak derivative. -/
theorem profile_peak_deriv_bounds {m : ℝ} (hm : 0 ≤ m) (hm1 : m < 1) (t : ℝ) :
    deriv (fun r => profile (1 - r) t) m ∈ Set.Icc 0 (cos t ^ 2) := by
  have hz := sub_pos.mpr hm1
  have hd := sub_pos.mpr (profile_lt_one hz (sub_le_self 1 hm) t)
  rw [(profile_peak_hasDerivAt hm hm1 t).deriv]
  constructor
  · exact div_nonneg (mul_nonneg hz.le (sq_nonneg _)) hd.le
  · rw [div_le_iff₀ hd, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only
      [(profile_mem_Icc hz.le (sub_le_self 1 hm) t).2]) (sq_nonneg _)

/-- Chain rule for a differentiable peak history at a fixed normalized position. -/
theorem profile_loading_rate {M : ℝ → ℝ} {τ r : ℝ}
    (hM : HasDerivAt M r τ) (hm : 0 ≤ M τ) (hm1 : M τ < 1) (hr : 0 ≤ r) (t : ℝ) :
    HasDerivAt (fun s => profile (1 - M s) t)
      ((1 - M τ) * cos t ^ 2 / (1 - profile (1 - M τ) t) * r) τ ∧
    0 ≤ deriv (fun s => profile (1 - M s) t) τ := by
  have h := (profile_peak_hasDerivAt hm hm1 t).comp τ hM
  refine ⟨h, ?_⟩
  change 0 ≤ deriv ((fun m => profile (1 - m) t) ∘ M) τ
  rw [h.deriv, ← (profile_peak_hasDerivAt hm hm1 t).deriv]
  exact mul_nonneg (profile_peak_deriv_bounds hm hm1 t).1 hr

/-- At unit peak rate the ratio of the comparison coefficient to the derivative
at this interior point equals four. -/
theorem profile_rate_counterexample :
    0 < π / 3 ∧ π / 3 < π / 2 ∧
    let actual := deriv (fun m => profile (1 - m) (π / 3)) (1 / 2)
    let printed := (1 - (1 / 2 : ℝ)) / (1 - profile (1 - 1 / 2) (π / 3))
    0 < actual ∧ printed = 4 * actual ∧ actual < printed := by
  refine ⟨by positivity, by linarith [Real.pi_pos], ?_⟩
  dsimp
  have hd := sub_pos.mpr (profile_lt_one (z := 1 - 1 / 2) (by norm_num)
    (by norm_num) (π / 3))
  rw [(profile_peak_hasDerivAt (m := 1 / 2) (by norm_num) (by norm_num) _).deriv,
    Real.cos_pi_div_three]
  have hp : 0 < (1 - 1 / 2) * (1 / 2) ^ 2 / (1 - profile (1 - 1 / 2) (π / 3)) :=
    div_pos (by norm_num) hd
  refine ⟨hp, by ring, ?_⟩
  exact (div_lt_div_iff_of_pos_right hd).mpr (by norm_num)

/-- Removing strict interior positivity permits a later zero of the periodic extension.
This example concerns the active ODE and tip data, not a single connected physical band. -/
theorem ActiveBalance.width_counterexample :
    ∃ (u v : ℝ → ℝ) (T : ℝ), ActiveBalance u v (1 / 4) T ∧
      0 < T ∧ u 0 = 1 / 2 ∧ v 0 = 0 ∧ T ≠ π / 2 ∧
      (∀ x ∈ Set.Icc 0 T, u x ∈ Set.Icc 0 (1 / 2)) ∧
      u (π / 2) = 0 ∧ π / 2 < T := by
  have hz : (0 : ℝ) < 1 / 2 := by norm_num
  have hz1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hcos : cos (π / 2 + π) = 0 := by rw [cos_add_pi, cos_pi_div_two, neg_zero]
  refine ⟨profile (1 / 2), deriv (profile (1 / 2)), π / 2 + π, ?_, by positivity, ?_,
    profile_deriv_center hz hz1, ne_of_gt (by linarith [Real.pi_pos]), ?_,
    profile_tip _, by linarith [Real.pi_pos]⟩
  · rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num]
    refine ⟨fun t _ => (profile_hasDerivAt hz hz1 t).continuousAt.continuousWithinAt,
      fun t _ => (profile_ode hz hz1 t).continuousAt.continuousWithinAt,
      fun t _ => profile_lt_one hz hz1 t, ?_, by simp [profile, hcos], ?_⟩
    · intro t _
      exact ⟨by simpa only [(profile_hasDerivAt hz hz1 t).deriv] using profile_hasDerivAt hz hz1 t,
        profile_ode hz hz1 t⟩
    · rw [(profile_hasDerivAt hz hz1 _).deriv, hcos]
      simp
  · rw [profile_center hz.le]
    norm_num
  · intro t _
    simpa only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] using profile_mem_Icc hz.le hz1 t

/-- Vanishing Cauchy data at both tips permit differentiable pasting. -/
theorem profile_tip_data {z t : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (ht : |t| = π / 2) :
    profile z t = 0 ∧ deriv (profile z) t = 0 := by
  have hc : cos t = 0 := by
    have hc' := Real.cos_pi_div_two
    rw [← ht] at hc'
    rcases le_total 0 t with h|h
    · simpa [abs_of_nonneg h] using hc'
    · simpa [abs_of_nonpos h] using hc'
  rw [(profile_hasDerivAt hz hz1 t).deriv]
  simp [profile, hc]

/-- Gluing the zero exterior to the active solution gives the true derivative at the tips. -/
theorem bandProfile_hasDerivAt {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (t : ℝ) :
    HasDerivAt (bandProfile z) (if |t| ≤ π / 2 then deriv (profile z) t else 0) t := by
  have hi : HasDerivAt (profile z) (deriv (profile z) t) t :=
    (profile_hasDerivAt hz hz1 t).differentiableAt.hasDerivAt
  rcases lt_trichotomy |t| (π / 2) with ht|ht|ht
  · rw [ite_eq_left ht.le]
    apply hi.congr_of_eventuallyEq
    exact (continuous_abs.continuousAt.eventually_lt continuousAt_const ht).mono
      fun x h => by simp [bandProfile, h.le]
  · obtain ⟨h0, h1⟩ := profile_tip_data hz hz1 ht
    rw [ite_eq_left ht.le, h1]
    let S := {x : ℝ | |x| ≤ π / 2}
    have hl : HasDerivWithinAt (bandProfile z) 0 S t := by
      exact (hi.congr_deriv h1).hasDerivWithinAt.congr_of_mem
        (fun x hx => by rw [bandProfile, ite_eq_left (show |x| ≤ π / 2 from hx)]) ht.le
    have hr : HasDerivWithinAt (bandProfile z) 0 Sᶜ t := by
      apply (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr
      · intro x hx
        rw [bandProfile, ite_eq_right (show ¬ |x| ≤ π / 2 from hx)]
      · simp [bandProfile, ht, h0]
    simpa only [Set.union_compl_self, hasDerivWithinAt_univ] using hl.union hr
  · rw [ite_eq_right (not_le.mpr ht)]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    exact (continuousAt_const.eventually_lt continuous_abs.continuousAt ht).mono
      fun x h => by simp [bandProfile, not_le.mpr h]

/-- Global C¹ regularity of the compact profile for every partial peak. -/
theorem bandProfile_C1 {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    Differentiable ℝ (bandProfile z) ∧ Continuous (deriv (bandProfile z)) := by
  refine ⟨fun t => (bandProfile_hasDerivAt hz hz1 t).differentiableAt, ?_⟩
  have eq : deriv (bandProfile z) =
      fun x => if |x| ≤ π / 2 then deriv (profile z) x else 0 :=
    funext fun t => (bandProfile_hasDerivAt hz hz1 t).deriv
  rw [eq]
  have hc : Continuous (deriv (profile z)) :=
    continuous_iff_continuousAt.mpr fun t => (profile_ode hz hz1 t).continuousAt
  exact hc.if_le continuous_const continuous_abs continuous_const
    fun _ ht => (profile_tip_data hz hz1 ht).2

/-- Full damage changes the regularity class at the center. -/
theorem profile_full (t : ℝ) : profile 0 t = 1 - |sin t| := by
  simp only [profile, zero_pow (by decide : 2 ≠ 0), sub_zero, one_mul]
  rw [show 1 - cos t ^ 2 = sin t ^ 2 by linarith [sin_sq_add_cos_sq t], Real.sqrt_sq_eq_abs]

/-- The limiting field has slopes +1 and -1 at the center, hence has no classical derivative. -/
theorem bandProfile_cusp :
    HasDerivWithinAt (bandProfile 0) 1 (Set.Icc (-(π / 2)) 0) 0 ∧
    HasDerivWithinAt (bandProfile 0) (-1) (Set.Icc 0 (π / 2)) 0 ∧
    ¬ DifferentiableAt ℝ (bandProfile 0) 0 := by
  have hp := Real.pi_div_two_pos
  have hl : HasDerivWithinAt (bandProfile 0) 1 (Set.Icc (-(π / 2)) 0) 0 := by
    have h := ((Real.hasDerivAt_sin 0).neg.const_sub 1).congr_deriv (show - -cos 0 = 1 by simp)
    refine h.hasDerivWithinAt.congr_of_mem ?_ ⟨by linarith, le_rfl⟩
    intro t ht
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (x := -t) (by linarith [ht.2])
      (by linarith [ht.1])
    rw [Real.sin_neg] at hsin
    rw [bandProfile, ite_eq_left (by rw [abs_of_nonpos ht.2]; linarith [ht.1]),
      profile_full, abs_of_nonpos (by linarith)]
    rfl
  have hr : HasDerivWithinAt (bandProfile 0) (-1) (Set.Icc 0 (π / 2)) 0 := by
    have h := ((Real.hasDerivAt_sin 0).const_sub 1).congr_deriv (show -cos 0 = -1 by simp)
    refine h.hasDerivWithinAt.congr_of_mem ?_ ⟨le_rfl, hp.le⟩
    intro t ht
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
    rw [bandProfile, ite_eq_left (by rw [abs_of_nonneg ht.1]; exact ht.2),
      profile_full, abs_of_nonneg hsin]
  refine ⟨hl, hr, ?_⟩
  intro hd
  have e₁ := (uniqueDiffOn_Icc (show -(π / 2) < 0 by linarith) 0 ⟨by linarith, le_rfl⟩).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt hl
  have e₂ := (uniqueDiffOn_Icc hp 0 ⟨le_rfl, hp.le⟩).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt hr
  linarith

end LeanPF.Wu
