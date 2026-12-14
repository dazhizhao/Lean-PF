module

public import LeanPF.Wu2018.Model

/-! # Relaxation of scalar elastic energy by linear opening costs -/

@[expose] public section
namespace LeanPF.Gamma
open Set Filter
open scoped Topology

/-- Energy per unit length at total strain e. -/
noncomputable def bulk (E f e : ℝ) :=
  if |e| ≤ f / E then E * e ^ 2 / 2 else f * |e| - f ^ 2 / (2 * E)

/-- Linear softening integrated up to the nonnegative opening w, with saturation. -/
noncomputable def cohesive (G f w : ℝ) :=
  if w ≤ 2 * G / f then f * w - f ^ 2 * w ^ 2 / (4 * G) else G

/-- Elastic part of the optimal strain split. -/
noncomputable def elasticPart (E f e : ℝ) :=
  if |e| ≤ f / E then e else if 0 ≤ e then f / E else -(f / E)

variable {E f G : ℝ}

theorem elasticPart_stress (hE : 0 < E) (hf : 0 < f) (e : ℝ) :
    |E * elasticPart E f e| ≤ f := by
  rw [abs_mul, abs_of_pos hE]
  unfold elasticPart
  split_ifs with he
  · exact (mul_comm E _).trans_le ((le_div_iff₀ hE).mp he)
  · rw [abs_of_pos (div_pos hf hE), mul_div_cancel₀ _ hE.ne']
  · rw [abs_neg, abs_of_pos (div_pos hf hE), mul_div_cancel₀ _ hE.ne']

theorem bulk_dual_value (hE : 0 < E) (f e : ℝ) :
    bulk E f e = E * elasticPart E f e * e - E * elasticPart E f e ^ 2 / 2 := by
  unfold bulk elasticPart
  split_ifs with he hs
  · ring
  · rw [abs_of_nonneg hs]
    field_simp
  · rw [abs_of_neg (lt_of_not_ge hs)]
    field_simp

theorem bulk_at_elasticPart (hE : 0 < E) (f e : ℝ) :
    E * elasticPart E f e ^ 2 / 2 + f * |e - elasticPart E f e| = bulk E f e := by
  unfold elasticPart bulk
  split_ifs with he hs
  · simp
  · rw [abs_of_nonneg hs] at he ⊢
    rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge he))]
    field_simp
    ring
  · rw [abs_of_neg (lt_of_not_ge hs)] at he ⊢
    rw [abs_of_neg (show e - -(f / E) < 0 by linarith)]
    field_simp
    ring

/-- The excess energy controls the squared distance from the unique minimizer. -/
theorem bulk_gap (hE : 0 < E) (hf : 0 < f) (e q : ℝ) :
    bulk E f e + E * (q - elasticPart E f e) ^ 2 / 2 ≤ E * q ^ 2 / 2 + f * |e - q| := by
  have h : E * elasticPart E f e * (e - q) ≤ f * |e - q| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (elasticPart_stress hE hf e) (abs_nonneg _)
  rw [bulk_dual_value hE]
  linarith only [h]

theorem bulk_isLeast (hE : 0 < E) (hf : 0 < f) (e : ℝ) :
    IsLeast (range fun q : ℝ => E * q ^ 2 / 2 + f * |e - q|) (bulk E f e) := by
  refine ⟨⟨_, bulk_at_elasticPart hE f e⟩, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact (le_add_of_nonneg_right (by positivity)).trans (bulk_gap hE hf e q)

theorem bulk_eq_iff (hE : 0 < E) (hf : 0 < f) (e q : ℝ) :
    E * q ^ 2 / 2 + f * |e - q| = bulk E f e ↔ q = elasticPart E f e := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ bulk_at_elasticPart hE f e⟩
  by_contra hn
  have hp := mul_pos hE (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  linarith only [h, hp, bulk_gap hE hf e q]

theorem bulk_lt_elastic_iff (hE : 0 < E) (hf : 0 < f) (e : ℝ) :
    bulk E f e < E * e ^ 2 / 2 ↔ f / E < |e| := by
  by_cases h : |e| ≤ f / E
  · simp [bulk, h, not_lt.mpr h]
  refine iff_of_true ?_ (lt_of_not_ge h)
  have hh : e ≠ elasticPart E f e := by
    intro he
    apply h
    rw [he]
    have hh := elasticPart_stress hE hf e
    rwa [abs_mul, abs_of_pos hE, mul_comm, ← le_div_iff₀ hE] at hh
  have hp := mul_pos hE (sq_pos_of_ne_zero (sub_ne_zero.mpr hh))
  have hm := bulk_gap hE hf e e
  simp only [sub_self, abs_zero, mul_zero, add_zero] at hm
  linarith only [hm,hp]

/-- The dual problem has a hard stress cap. -/
theorem bulk_isGreatest (hE : 0 < E) (hf : 0 < f) (e : ℝ) :
    IsGreatest ((fun s => s * e - s ^ 2 / (2 * E)) '' Icc (-f) f) (bulk E f e) := by
  refine ⟨⟨E * elasticPart E f e, abs_le.mp (elasticPart_stress hE hf e), ?_⟩, ?_⟩
  · rw [bulk_dual_value hE]
    field_simp
  rintro _ ⟨s, hs, rfl⟩
  let q := elasticPart E f e
  have h : s * (e - q) ≤ f * |e - q| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr hs) (abs_nonneg _)
  rw [← bulk_at_elasticPart hE]
  change s * e - s ^ 2 / (2 * E) ≤ E * q ^ 2 / 2 + f * |e - q|
  field_simp
  nlinarith only [sq_nonneg (E * q - s), mul_le_mul_of_nonneg_left h hE.le]

theorem bulk_recession (hE : 0 < E) (hf : 0 < f) (e : ℝ) :
    Tendsto (fun t : ℝ => bulk E f (t * e) / t) atTop (𝓝 (f * |e|)) := by
  have hp : Tendsto (fun t : ℝ => f ^ 2 / (2 * E) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl := (tendsto_const_nhds (x := f * |e|)).sub hp
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    let s := if 0 ≤ e then f else -f
    have hs : s ∈ Icc (-f) f := by unfold s; split <;> constructor <;> linarith
    have h := (bulk_isGreatest hE hf (t * e)).2 ⟨s, hs, rfl⟩
    have he : s * (t * e) - s ^ 2 / (2 * E) = f * |e| * t - f ^ 2 / (2 * E) := by
      unfold s
      split
      · rw [abs_of_nonneg (by assumption)]
        ring
      · rw [abs_of_neg (by linarith)]
        ring
    dsimp only at h
    rw [he] at h
    simpa [sub_div, ht.ne'] using div_le_div_of_nonneg_right h ht.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := (bulk_isLeast hE hf (t * e)).2 ⟨0, rfl⟩
    rw [div_le_iff₀ ht]
    simpa [abs_mul, abs_of_pos ht, mul_left_comm, mul_assoc, mul_comm] using h

end LeanPF.Gamma
