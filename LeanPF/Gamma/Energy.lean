module

public import LeanPF.Wu2018.Global
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Physical energy with A=b*a₀, valid also at v=0. AC representatives on a rod. -/

@[expose] public section
namespace LeanPF.Gamma
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable def weight (b A v : ℝ) := v^2/(v^2 + (A/b)*(1-v^2))

noncomputable def density (E G b A : ℝ) (u v : ℝ → ℝ) (x : ℝ) :=
  E/2 * (v x^2/(v x^2 + (A/b)*(1-v x^2))) * deriv u x ^ 2 +
    G/π * ((1-v x^2)/b + b*deriv v x^2)

structure Admissible (a d : ℝ) (u v : ℝ → ℝ) : Prop where
  range : ∀ x ∈ Icc a d, v x ∈ Icc (0 : ℝ) 1
  acU : AbsolutelyContinuousOnInterval u a d
  acV : AbsolutelyContinuousOnInterval v a d
  sqU : IntervalIntegrable (fun x => deriv u x ^ 2) volume a d
  sqV : IntervalIntegrable (fun x => deriv v x ^ 2) volume a d

variable {E G b A a d : ℝ} {u v : ℝ → ℝ}

theorem denominator (hb : 0 < b) (hA : 0 < A) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    0 < w^2 + (A/b)*(1-w^2) := by
  rcases eq_or_lt_of_le hw.1 with he | hp
  · rw [← he]
    simp [div_pos hA hb]
  exact add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (div_pos hA hb).le (by nlinarith [hw.2]))

theorem density_nonneg (hE : 0 < E) (hG : 0 < G) (hb : 0 < b) (hA : 0 < A)
    {x : ℝ} (hv : v x ∈ Icc (0 : ℝ) 1) : 0 ≤ density E G b A u v x := by
  have hd := denominator hb hA hv
  have ha : 0 ≤ 1 - v x ^ 2 := by nlinarith [hv.1,hv.2]
  unfold density
  positivity

theorem Admissible.integrable (h : Admissible a d u v) (had : a < d)
    (hb : 0 < b) (hA : 0 < A) (E G : ℝ) :
    IntervalIntegrable (density E G b A u v) volume a d := by
  have hv := h.acV.continuousOn
  have hw : ContinuousOn (fun t => E/2 * (v t^2/(v t^2 + (A/b)*(1-v t^2)))) (uIcc a d) := by
    refine continuousOn_const.mul (ContinuousOn.div (hv.pow 2) (by fun_prop) ?_)
    rw [uIcc_of_le had.le]
    exact fun t ht => (denominator hb hA (h.range t ht)).ne'
  have hh : ContinuousOn (fun t => (1-v t^2)/b) (uIcc a d) := by fun_prop
  exact (h.sqU.continuousOn_mul hw).add
    ((hh.intervalIntegrable.add (h.sqV.const_mul b)).const_mul (G/π))

end LeanPF.Gamma
