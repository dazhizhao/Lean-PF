module

public import LeanPF.Gamma.Cell
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Parametric law on a prescribed window narrower than the natural band

Here T is the full width in units of b, so T = 2R for a half-width Rb.
This module studies the proposed scalar law. The variational identification
of the minimum on a fixed window is a separate problem.
-/

@[expose] public section

namespace LeanPF.Gamma
open Real Set

noncomputable def turn (T β : ℝ) := sin β / sin T
noncomputable def separation (T β : ℝ) := (β - T * turn T β) / π
noncomputable def confined (T β : ℝ) :=
  (T * (1 - turn T β ^ 2) + 2 * (cos T - cos β) / sin T) / π

variable {T β s : ℝ}

theorem turn_start (hT : T ∈ Ioo (0 : ℝ) π) : turn T T = 1 :=
  div_self (sin_pos_of_mem_Ioo hT).ne'

theorem turn_end (T : ℝ) : turn T π = 0 := by simp [turn]

theorem separation_start (hT : T ∈ Ioo (0 : ℝ) π) : separation T T = 0 := by
  simp [separation, turn_start hT]

theorem separation_end (T : ℝ) : separation T π = 1 := by
  simp [separation, turn_end, pi_ne_zero]

theorem confined_start (hT : T ∈ Ioo (0 : ℝ) π) : confined T T = 0 := by
  simp [confined, turn_start hT]

theorem separation_continuous (T : ℝ) : Continuous (separation T) := by
  unfold separation turn
  fun_prop

theorem turn_hasDerivAt (T β : ℝ) : HasDerivAt (turn T) (cos β / sin T) β :=
  (hasDerivAt_sin β).div_const _

theorem separation_hasDerivAt (T β : ℝ) :
    HasDerivAt (separation T) ((1 - T * (cos β / sin T)) / π) β :=
  ((hasDerivAt_id' β).sub ((turn_hasDerivAt T β).const_mul T)).div_const π

/-- The work derivative in the angle parameter. -/
theorem confined_hasDerivAt (T β : ℝ) :
    HasDerivAt (confined T) (2 * turn T β * deriv (separation T) β) β := by
  have hd := (((((turn_hasDerivAt T β).pow 2).const_sub 1).const_mul T).add
    ((((hasDerivAt_cos β).const_sub (cos T)).const_mul 2).div_const (sin T))).div_const π
  convert! hd using 1
  rw [(separation_hasDerivAt T β).deriv]
  unfold turn
  ring

/-- Positivity at the left endpoint follows from strict decrease of cos on [0,π]. -/
theorem separation_deriv_pos (hT : T ∈ Ioo (0 : ℝ) π) (hβ : β ∈ Icc T π) :
    0 < deriv (separation T) β := by
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope sin cos hT.1 continuous_sin.continuousOn
    (fun t _ => hasDerivAt_sin t)
  rw [sin_zero, sub_zero, sub_zero] at he
  have hs := sin_pos_of_mem_Ioo hT
  have hc := strictAntiOn_cos ⟨hx.1.le,(hx.2.trans hT.2).le⟩
    ⟨hT.1.le.trans hβ.1,hβ.2⟩ (hx.2.trans_le hβ.1)
  rw [he,lt_div_iff₀ hT.1] at hc
  rw [(separation_hasDerivAt T β).deriv, ← mul_div_assoc]
  exact div_pos (sub_pos.mpr ((div_lt_one hs).mpr (by rwa [mul_comm]))) pi_pos

theorem separation_strictMono (hT : T ∈ Ioo (0 : ℝ) π) :
    StrictMonoOn (separation T) (Icc T π) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (separation_continuous T).continuousOn
    (fun _ hβ => separation_deriv_pos hT (interior_subset hβ))

theorem separation_range (hT : T ∈ Ioo (0 : ℝ) π) (hβ : β ∈ Icc T π) :
    separation T β ∈ Icc (0 : ℝ) 1 := by
  have hm := (separation_strictMono hT).monotoneOn
  exact ⟨(separation_start hT).symm.trans_le (hm (left_mem_Icc.mpr hT.2.le) hβ hβ.1),
    (hm hβ (right_mem_Icc.mpr hT.2.le) hβ.2).trans_eq (separation_end T)⟩

theorem separation_inverse (hT : T ∈ Ioo (0 : ℝ) π) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃! β, β ∈ Icc T π ∧ separation T β = s := by
  obtain ⟨β, hβ, he⟩ := intermediate_value_Icc hT.2.le
    (separation_continuous T).continuousOn
    (show s ∈ Icc (separation T T) (separation T π) by
      rwa [separation_start hT, separation_end])
  exact ⟨β,⟨hβ,he⟩,fun _ h => (separation_strictMono hT).injOn h.1 hβ (h.2.trans he.symm)⟩

/-- The strict sine chord inequality gives a higher traction at a fixed opening. -/
theorem turn_gt_linear (hT : T ∈ Ioo (0 : ℝ) π) (hβ : β ∈ Ioo T π) :
    1 - separation T β < turn T β := by
  have hs := sin_pos_of_mem_Ioo hT
  have h := sub_pos.mpr hT.2
  let a := (π - β) / (π - T)
  let b := (β - T) / (π - T)
  have ha : 0 < a := div_pos (sub_pos.mpr hβ.2) h
  have hb : 0 < b := div_pos (sub_pos.mpr hβ.1) h
  have hab : a + b = 1 := by unfold a b; field_simp; ring
  have hx : a * T + b * π = β := by unfold a b; field_simp; ring
  have hc := strictConcaveOn_sin_Icc.2 ⟨hT.1.le,hT.2.le⟩ ⟨pi_pos.le,le_rfl⟩
    hT.2.ne ha hb hab
  simp only [smul_eq_mul, sin_pi, mul_zero, add_zero, hx] at hc
  unfold a at hc
  unfold separation turn
  field_simp at hc ⊢
  linarith

/-- At any positive opening the prescribed narrow window has a strict
energy excess over the unconfined linear-softening law. -/
theorem confined_gt_surface (hT : T ∈ Ioo (0 : ℝ) π) (hβ : β ∈ Ioc T π) :
    surface (separation T β) < confined T β := by
  let D := fun t => confined T t - (1 - (1 - separation T t) ^ 2)
  have hd (t : ℝ) : HasDerivAt D
      (2 * (turn T t - (1 - separation T t)) * deriv (separation T) t) t := by
    have ht := (separation_hasDerivAt T t).differentiableAt.hasDerivAt
    convert! (confined_hasDerivAt T t).sub (((ht.const_sub 1).pow 2).const_sub 1) using 1
    ring
  have hm : StrictMonoOn D (Icc T π) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    exact mul_pos (mul_pos two_pos (sub_pos.mpr (turn_gt_linear hT ht)))
      (separation_deriv_pos hT (Ioo_subset_Icc_self ht))
  have hβ' := Ioc_subset_Icc_self hβ
  have hg := hm (left_mem_Icc.mpr hT.2.le) hβ' hβ.1
  rw [show D T = 0 by simp [D,confined_start hT,separation_start hT]] at hg
  rw [surface_quadratic (separation_range hT hβ').2]
  exact sub_pos.mp hg

theorem turn_hardening (hT : T ∈ Ioo (0 : ℝ) π) :
    StrictMonoOn (turn T) (Icc T (π / 2)) := by
  intro x hx y hy h
  have hx' : x ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans (hT.1.le.trans hx.1),hx.2⟩
  exact div_lt_div_of_pos_right (strictMonoOn_sin hx' ⟨hx'.1.trans h.le, hy.2⟩ h)
    (sin_pos_of_mem_Ioo hT)

theorem turn_softening (hT : T ∈ Ioo (0 : ℝ) π) :
    StrictAntiOn (turn T) (Icc (π / 2) π) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold turn; fun_prop)
  intro x hx
  rw [interior_Icc] at hx
  rw [(turn_hasDerivAt T x).deriv]
  exact div_neg_of_neg_of_pos
    (cos_neg_of_pi_div_two_lt_of_lt hx.1 (hx.2.trans (lt_add_of_pos_right π pi_div_two_pos)))
    (sin_pos_of_mem_Ioo hT)

theorem turn_peak (hT : T ∈ Ioo (0 : ℝ) π) (h : T < π / 2) :
    IsGreatest (turn T '' Icc T π) (1 / sin T) ∧ 1 < 1 / sin T := by
  have he : turn T (π / 2) = 1 / sin T := by simp [turn]
  refine ⟨⟨⟨π/2, ⟨h.le, half_le_self pi_pos.le⟩, he⟩, ?_⟩, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact div_le_div_of_nonneg_right (sin_le_one x) (sin_pos_of_mem_Ioo hT).le
  · rw [← he, ← turn_start hT]
    exact turn_hardening hT (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h

/-- The initial rise above the unconfined strength occurs exactly below half
the natural band width. At or above that threshold the whole law decreases. -/
theorem hardening_iff (hT : T ∈ Ioo (0 : ℝ) π) :
    (∃ β ∈ Icc T π, 1 < turn T β) ↔ T < π / 2 := by
  constructor
  · rintro ⟨β,hβ,h⟩
    by_contra! hn
    have he := (turn_softening hT).antitoneOn ⟨hn,hT.2.le⟩ ⟨hn.trans hβ.1,hβ.2⟩ hβ.1
    exact h.not_ge (he.trans_eq (turn_start hT))
  · intro h
    obtain ⟨⟨⟨β,hβ,he⟩,_⟩,hp⟩ := turn_peak hT h
    exact ⟨β,hβ, hp.trans_eq he.symm⟩

end LeanPF.Gamma
