module

public import LeanPF.Gamma.Partition
public import LeanPF.Gamma.CellLimit

/-! Engineering competitors. Concatenate finitely many H¹ pieces and
charge changes of trace at their right endpoints. Traces at the free
exterior boundary are optional and minimized out in the quotient. -/

@[expose] public section
namespace LeanPF.Gamma
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

inductive Broken (E G A : ℝ) : ℝ → ℝ → (ℝ → ℝ) → ℝ → Prop
  | piece {a d : ℝ} {u : ℝ → ℝ} (had : a < d) (h : AbsolutelyContinuousOnInterval u a d)
      (hi : IntervalIntegrable (fun x => deriv u x ^ 2) volume a d) :
      Broken E G A a d u (E/2 * ∫ x in a..d, deriv u x ^ 2)
  | jump {a d : ℝ} {u w : ℝ → ℝ} {r : ℝ} (h : Broken E G A a d u r)
      (hw : EqOn w u (Ico a d)) :
      Broken E G A a d w (r + G * surface (strength E G A * |w d - u d| / (2*G)))
  | split {a c d : ℝ} {u : ℝ → ℝ} {r s : ℝ}
      (h : Broken E G A a c u r) (k : Broken E G A c d u s) :
      Broken E G A a d u (r+s)

variable {L : ℝ}

noncomputable def sharp (E G A : ℝ) (p : Field L) : ℝ≥0∞ :=
  ⨅ (u : ℝ → ℝ) (r : ℝ) (_ : Broken E G A 0 L u r) (_ : u =ᵐ[rod L] p), ENNReal.ofReal r

end LeanPF.Gamma
