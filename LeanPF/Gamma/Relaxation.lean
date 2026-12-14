module

public import LeanPF.Gamma.Convergence
public import LeanPF.Gamma.SharpLower
public import LeanPF.Gamma.SharpUpper
public import Mathlib.Topology.Semicontinuity.Basic

/-! The Γ-limit is precisely the L¹ relaxation of the finite-crack engineering energy. -/

@[expose] public section
namespace LeanPF.Gamma
open Real MeasureTheory Set Filter
open scoped Topology ENNReal

theorem Converges.lsc {X : Type*} [MetricSpace X] {F : ℕ → X → ℝ≥0∞}
    {J : X → ℝ≥0∞} (h : Converges F J) : LowerSemicontinuous J := by
  intro p r hr
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  obtain ⟨ε,hε,he⟩ := lower_iff_local.mp (h.1 p) s hs'
  filter_upwards [Metric.ball_mem_nhds p (half_pos hε)] with q hq
  by_contra! hh
  obtain ⟨n,hn,hk⟩ := (he.and (recovery_iff_local.mp (h.2 q) _ (half_pos hε) s
    (lt_of_le_of_lt hh hs))).exists
  obtain ⟨y,hy,hF⟩ := hk
  exact hF.not_ge (hn y ((dist_triangle y q p).trans_lt
    ((add_lt_add hy (Metric.mem_ball.mp hq)).trans_eq (add_halves ε)))).le

variable {L E G A : ℝ}

theorem partition_lsc (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) :
    LowerSemicontinuous (partition E G A (L := L)) := by
  let v : Field L := Integrable.toL1 (fun _ => 1) (integrable_const _)
  have hv : ∀ᵐ t ∂rod L, v t = 1 := (integrable_const (μ := rod L) (1:ℝ)).coeFn_toL1
  have h := (positive_convergence hL hE hG hA
    (b := fun n : ℕ => 1/((n:ℝ)+1)) (α := fun _ => A) (fun _ => by positivity)
    (fun _ => hA) tendsto_one_div_add_atTop_nhds_zero_nat tendsto_const_nhds).lsc
  have he (p : Field L) : target E G A (p,v) = partition E G A p := by
    rw [target,ite_eq_left hv]
  intro p r hr
  rw [← he] at hr
  have hc : Continuous (fun x : Field L => (x,v)) := continuous_id.prodMk continuous_const
  filter_upwards [(hc.tendsto p).eventually (h (p,v) r hr)] with q hq
  rwa [← he]

/-- The supremal lower semicontinuous minorant is attained by the essential partition cost.
The sharp comparator is defined by explicit H¹ pieces and paid jumps. -/
theorem relaxation (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) :
    IsGreatest {J : Field L → ℝ≥0∞ | LowerSemicontinuous J ∧ J ≤ sharp E G A}
      (partition E G A) := by
  refine ⟨⟨partition_lsc hL hE hG hA,partition_le_sharp hL hE hG hA⟩,?_⟩
  rintro J ⟨hj,hle⟩ p
  by_contra! h
  obtain ⟨R,hr,hr'⟩ := exists_between h
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (hj p R hr')
  obtain ⟨q,hq,hq'⟩ := sharp_recover hL hE hG hA hε hr
  exact (he hq).not_ge ((hle q).trans hq'.le)

/-- Full recovery, including arbitrary L¹ fields and both infinite and finite values. -/
theorem sharp_convergence (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) :
    Converges (fun _ => sharp (L := L) E G A) (partition E G A) := by
  constructor
  · intro p P hP
    apply lower_iff_local.mpr _ P hP
    intro r hr
    obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (partition_lsc hL hE hG hA p r hr)
    exact ⟨ε,hε,.of_forall fun _ q hq => (he hq).trans_le (partition_le_sharp hL hE hG hA q)⟩
  · intro p
    apply recovery_of_local
    exact fun _ hε _ hr => .of_forall fun _ => sharp_recover hL hE hG hA hε hr

end LeanPF.Gamma
