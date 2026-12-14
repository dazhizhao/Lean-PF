module

public import LeanPF.Gamma.Functional
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Recovery for diverging A in the full product of L¹ spaces

At fixed smooth displacement, take the constant integrity v = 1 - b / √A.
Both contributions vanish at least as fast as 1 / √A for that displacement.
Smooth compactly supported approximation in L¹ then removes all regularity
restrictions on the target displacement.
-/

@[expose] public section
namespace LeanPF.Gamma
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

variable {L E G b A : ℝ}

theorem diffuse_weight {k : ℝ} (hb : 0 < b) (hA : 0 < A)
    (hk : 0 < k) (he : A * k ^ 2 = 1) (h : b * k ≤ 1) :
    weight b A (1 - b * k) ≤ k ∧ (1 - (1 - b * k) ^ 2) / b ≤ 2 * k := by
  let v := 1 - b * k
  have hv : v ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr h, sub_le_self _ (by positivity)⟩
  have hg : 1 - v ^ 2 = b * k * (1 + v) := by unfold v; ring
  have hw : k * (A / b * (1 - v ^ 2)) = 1 + v := by
    rw [hg,show k * (A / b * (b * k * (1 + v))) = A * k ^ 2 * (1 + v) by field_simp,
      he,one_mul]
  constructor
  · apply (div_le_iff₀ (denominator hb hA hv)).mpr
    change v ^ 2 ≤ k * (v ^ 2 + A / b * (1 - v ^ 2))
    rw [mul_add,hw]
    nlinarith only [hv.1,hv.2,mul_nonneg hk.le (sq_nonneg v)]
  · apply (div_le_iff₀ hb).mpr
    linarith only [sq_nonneg (b * k)]

/-- A uniform small-amplitude damage test at fixed smooth displacement.
The rate depends on the Dirichlet integral of this particular test. -/
theorem diffuse_bound {k : ℝ} {u : ℝ → ℝ} (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hb : 0 < b) (hA : 0 < A) (hk : 0 < k) (he : A * k ^ 2 = 1) (h : b * k ≤ 1)
    (hu : ContDiff ℝ 1 u) :
    Admissible 0 L u (fun _ => 1 - b * k) ∧
      raw L E G b A (u, fun _ => 1 - b * k) ≤
        k * (∫ x in (0 : ℝ)..L, E / 2 * deriv u x ^ 2 + 2 * G / π) := by
  have hv : ContDiff ℝ 1 (fun _ : ℝ => 1 - b * k) := contDiff_const
  have had : Admissible 0 L u (fun _ => 1 - b * k) :=
    ⟨fun _ _ => ⟨sub_nonneg.mpr h,sub_le_self _ (by positivity)⟩,
      hu.contDiffOn.absolutelyContinuousOnInterval,hv.contDiffOn.absolutelyContinuousOnInterval,
      ((hu.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _,
      ((hv.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _⟩
  refine ⟨had,?_⟩
  unfold raw
  rw [← intervalIntegral.integral_const_mul]
  have hi : Continuous (fun x => k * (E / 2 * deriv u x ^ 2 + 2 * G / π)) :=
    continuous_const.mul ((continuous_const.mul ((hu.continuous_deriv le_rfl).pow 2)).add
      continuous_const)
  apply intervalIntegral.integral_mono_on hL.le (had.integrable hL hb hA E G)
    (hi.intervalIntegrable _ _)
  intro x _
  obtain ⟨hw,hv'⟩ := diffuse_weight hb hA hk he h
  have hπ := Real.pi_pos
  unfold density
  unfold weight at hw
  rw [deriv_const, mul_div_assoc 2 G π]
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ E / 2 * deriv u x ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hv' (show 0 ≤ G / π by positivity)]

/-- Approximation for arbitrary displacement classes, including those outside BV.
The order is first to select a smooth L¹ approximation, then take n large enough. -/
theorem degenerate_recovery {b A : ℕ → ℝ} {p : State L}
    (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hb : ∀ n, 0 < b n)
    (hA : ∀ n, 0 < A n) (ht : Tendsto b atTop (𝓝 0)) (htop : Tendsto A atTop atTop)
    (hp : ∀ᵐ x ∂rod L, p.2 x = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ q : State L, dist q p < ε ∧
      phase E G (b n) (A n) q ≤ ENNReal.ofReal ε := by
  obtain ⟨g,⟨u,hgu,_,hu⟩,hg⟩ :=
    (Lp.dense_hasCompactSupport_contDiff (μ := rod L) (F := ℝ)
      (p := 1) ENNReal.one_ne_top).exists_dist_lt p.1 hε
  have hu' : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  let k (n : ℕ) := (sqrt (A n))⁻¹
  let v (n : ℕ) := 1 - b n * k n
  let K := ∫ x in (0 : ℝ)..L, E / 2 * deriv u x ^ 2 + 2 * G / π
  have hk : Tendsto k atTop (𝓝 0) := (Real.tendsto_sqrt_atTop.comp htop).inv_tendsto_atTop
  have hbk := ht.mul hk
  rw [zero_mul] at hbk
  have hsmall : Tendsto (fun n => k n * K) atTop (𝓝 0) := by simpa using hk.mul_const K
  have hv : Tendsto v atTop (𝓝 1) := by simpa [v] using hbk.const_sub 1
  have hvs := hv.smul_const p.2
  rw [one_smul] at hvs
  filter_upwards [hbk.eventually (gt_mem_nhds zero_lt_one), hsmall.eventually (gt_mem_nhds hε),
    Metric.tendsto_nhds.mp hvs ε hε] with n hbn hn hvn
  have hk' : 0 < k n := inv_pos.mpr (Real.sqrt_pos.mpr (hA n))
  have he : A n * k n ^ 2 = 1 := by
    rw [show k n = (sqrt (A n))⁻¹ by rfl,inv_pow,Real.sq_sqrt (hA n).le,
      mul_inv_cancel₀ (hA n).ne']
  obtain ⟨had, hraw⟩ := diffuse_bound hL hE hG (hb n) (hA n) hk' he hbn.le hu'
  let q : State L := (g, v n • p.2)
  have hrep : Represents q (u,fun _ => v n) := by
    refine ⟨had,hgu.symm,?_⟩
    filter_upwards [hp,Lp.coeFn_smul (v n) p.2] with x hx hy
    change v n = (v n • p.2 : Field L) x
    rw [hy, Pi.smul_apply,hx,smul_eq_mul,mul_one]
  refine ⟨q,?_,?_⟩
  · rw [Prod.dist_eq]
    exact max_lt (by simpa [q, dist_comm] using hg) hvn
  rw [phase_eval hL hrep]
  exact ENNReal.ofReal_le_ofReal (hraw.trans hn.le)

end LeanPF.Gamma
