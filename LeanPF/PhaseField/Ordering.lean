module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Fixed-centre comparison of two inverse cohesive profiles (W24, §3.3)
The equivalence uses a common field law. Support inclusion alone is insufficient.
-/

@[expose] public section

namespace LeanPF.Wu
open Set MeasureTheory

/-- Here g is b times the auxiliary dissipation function, and x is distance divided by b. -/
noncomputable def density (a g : ℝ → ℝ) (k s : ℝ) := 1 / Real.sqrt (a s - k * g s)

/-- The inverse law is imposed through its superlevel sets. The endpoints of the
integral may be singular. The front is measured from a common origin. -/
structure InverseBand (a g u : ℝ → ℝ) (k m D : ℝ) : Prop where
  width : 0 ≤ D
  bounds : ∀ x : ℝ, 0 ≤ x → u x ∈ Icc 0 m
  support : ∀ x : ℝ, 0 ≤ x → (0 < u x ↔ x < D)
  integrable : ∀ s ∈ Ioc 0 m, IntervalIntegrable (density a g k) volume 0 s
  inverse : ∀ s ∈ Ioc 0 m, ∀ x : ℝ, 0 ≤ x →
    (s ≤ u x ↔ x ≤ D - ∫ r in (0 : ℝ)..s, density a g k r)

/-- A two-state criterion, also applicable to non-associated opening laws.
Only ordering of the loading coefficients and positivity on the common open range enter. -/
theorem ordered_iff_width {a g u v : ℝ → ℝ} {k l m n D F : ℝ}
    (hu : InverseBand a g u k m D) (hv : InverseBand a g v l n F)
    (hm : m ≤ n) (hk : l ≤ k)
    (hg : ∀ s ∈ Ioo 0 m, 0 ≤ g s)
    (ha : ∀ s ∈ Ioo 0 m, 0 < a s - k * g s) :
    (∀ x : ℝ, 0 ≤ x → u x ≤ v x) ↔ D ≤ F := by
  constructor
  · intro h
    by_contra! hlt
    have huF := (hu.support F hv.width).mpr hlt
    exact (lt_irrefl F) ((hv.support F hv.width).mp (huF.trans_le (h F hv.width)))
  intro h x hx
  by_cases h0 : 0 < u x
  · have hs : u x ∈ Ioc 0 m := ⟨h0, (hu.bounds x hx).2⟩
    have ht : u x ∈ Ioc 0 n := ⟨h0, hs.2.trans hm⟩
    have hint : (∫ r in (0 : ℝ)..u x, density a g l r) ≤
        ∫ r in (0 : ℝ)..u x, density a g k r := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo h0.le (hv.integrable _ ht)
        (hu.integrable _ hs)
      intro r hr
      have hr' : r ∈ Ioo 0 m := ⟨hr.1, hr.2.trans_le hs.2⟩
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (ha r hr'))
        (Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_right hk (hg r hr')) _))
    exact (hv.inverse _ ht x hx).mpr
      (((hu.inverse _ hs x hx).mp le_rfl).trans (sub_le_sub h hint))
  exact (le_of_not_gt h0).trans (hv.bounds x hx).1

/-- A geometric family on the normalized half-band. Linear interpolation of the
shape factors gives a smooth loading parameter and keeps the tip slope zero. -/
noncomputable def geometric (m x : ℝ) :=
  m * (1-x^2)^2 * (1 - (4*m-2)*(1-(1-x^2)^2))

theorem geometric_shape {m : ℝ} (hm : m ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    geometric m 0 = m ∧ geometric m 1 = 0 ∧
    (∀ x ∈ Ico (0 : ℝ) 1, 0 < geometric m x) ∧
    AntitoneOn (geometric m) (Icc 0 1) := by
  have hm0 : 0 < m := by linarith [hm.1]
  have hb : 0 ≤ 4*m-2 := by linarith [hm.1]
  have hc : 4*m-2 ≤ 1 := by linarith [hm.2]
  have aux (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      (1-x^2)^2 ≤ 1 - (4*m-2)*(1-(1-x^2)^2) := by
    have hxx : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
    have hn : 0 ≤ 1-(1-x^2)^2 := by nlinarith [sq_nonneg x]
    linarith [mul_le_mul_of_nonneg_right hc hn]
  refine ⟨by simp [geometric],by simp [geometric],?_,?_⟩
  · intro x hx
    have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
    exact mul_pos (mul_pos hm0 (sq_pos_of_pos hp))
      ((sq_pos_of_pos hp).trans_le (aux x ⟨hx.1,hx.2.le⟩))
  intro x hx y hy hxy
  have hxy' : (1-y^2)^2 ≤ (1-x^2)^2 := by
    apply pow_le_pow_left₀ (by nlinarith [hy.1,hy.2])
    exact sub_le_sub_left (pow_le_pow_left₀ hx.1 hxy 2) _
  exact mul_le_mul (mul_le_mul_of_nonneg_left hxy' hm0.le)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hxy' _) hb) _)
    ((sq_nonneg _).trans (aux y hy)) (mul_nonneg hm0.le (sq_nonneg _))

/-- Both peaks and supports are ordered, but this interior point heals. -/
theorem geometric_crossing :
    geometric (3 / 4) (3 / 4) < geometric (1 / 2) (3 / 4) := by
  norm_num [geometric]

end LeanPF.Wu
