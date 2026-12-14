module

public import LeanPF.Gamma.Bulk
public import LeanPF.Gamma.Functional
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.Semicontinuity.Basic

/-! # A finite-crack sequence in L¹ on the unit open interval -/

@[expose] public section
namespace LeanPF.Gamma
open Set Function MeasureTheory Filter
open scoped Topology ENNReal

local notation "μ₁" => (volume.restrict (Icc (0 : ℝ) 1))

/-- n interior nodes and n+1 intervals. No boundary opening is charged. -/
noncomputable def crackNodes (n : ℕ) :=
  (Finset.Icc 1 n).image fun i : ℕ => (i : ℝ) / (n + 1)

/-- The slope q is the elastic strain off the cracks. -/
noncomputable def micro (e q : ℝ) (n : ℕ) (x : ℝ) :=
  q * x + (e - q) * (⌊((n : ℝ) + 1) * x⌋₊ : ℝ) / (n + 1)

noncomputable def jumpSize (u : ℝ → ℝ) (x : ℝ) := |rightLim u x - leftLim u x|

theorem crackNodes_card (n : ℕ) : (crackNodes n).card = n := by
  unfold crackNodes
  rw [Finset.card_image_of_injective, Nat.card_Icc]
  · omega
  intro i j h
  dsimp only at h
  exact_mod_cast (div_left_inj₀ (by positivity : (n : ℝ) + 1 ≠ 0)).mp h

theorem crackNodes_interior {n : ℕ} {x : ℝ} (hx : x ∈ crackNodes n) :
    x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hi, hi'⟩ := Finset.mem_Icc.mp hi
  have hj : (i : ℝ) ≤ n := by exact_mod_cast hi'
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem micro_affine_off (e q : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hn : x ∉ crackNodes n) :
    ∃ c : ℝ, micro e q n =ᶠ[𝓝 x] fun y => q * y + c := by
  let N : ℝ := n + 1
  let i := ⌊N * x⌋₊
  have hp : 0 < N := by unfold N; positivity
  have hx' : 0 < N * x := mul_pos hp hx.1
  have hlo : (i : ℝ) < N * x := by
    apply lt_of_le_of_ne (Nat.floor_le hx'.le)
    intro he
    change (i : ℝ) = N * x at he
    have hi : 0 < i := by exact_mod_cast he.trans_gt hx'
    have hlt : (i : ℝ) < (n : ℝ) + 1 :=
      he.trans_lt (mul_lt_of_lt_one_right hp hx.2)
    have hi' : i < n + 1 := by exact_mod_cast hlt
    apply hn
    refine Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi, by omega⟩, ?_⟩
    exact (div_eq_iff hp.ne').mpr (he.trans (mul_comm _ _))
  have hhi : N * x < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht : Tendsto (fun y => N * y) (𝓝 x) (𝓝 (N * x)) :=
    (continuous_const.mul continuous_id).tendsto x
  refine ⟨(e - q) * i / N, ?_⟩
  filter_upwards [ht (Ioo_mem_nhds hlo hhi)] with y hy
  have h : ⌊N * y⌋₊ = i := (Nat.floor_eq_iff
    (le_trans (Nat.cast_nonneg i) hy.1.le)).mpr ⟨hy.1.le, hy.2⟩
  change q * y + (e - q) * (⌊N * y⌋₊ : ℝ) / N = _
  rw [h]

theorem micro_regular (e q : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hn : x ∉ crackNodes n) : HasDerivAt (micro e q n) q x := by
  obtain ⟨c, hc⟩ := micro_affine_off e q n hx hn
  have h : HasDerivAt (fun y => q * y + c) q x := by
    simpa using ((hasDerivAt_id' x).const_mul q).add_const c
  exact h.congr_of_eventuallyEq hc

theorem micro_jump (e q : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ crackNodes n) :
    jumpSize (micro e q n) x = |e - q| / (n + 1) := by
  obtain ⟨i, hi, hi'⟩ := Finset.mem_image.mp hx
  let N : ℝ := n + 1
  let k := i - 1
  have hp : 0 < N := by unfold N; positivity
  have hxi : (i : ℝ) = x * N := (div_eq_iff hp.ne').mp hi'
  have hk : (i : ℝ) = (k : ℝ) + 1 := by
    have := (Finset.mem_Icc.mp hi).1
    exact_mod_cast (show i = k + 1 by unfold k; omega)
  have hL : leftLim (micro e q n) x = q * x + (e - q) * k / N := by
    apply leftLim_eq_of_tendsto
    have hc : Continuous (fun y : ℝ => q * y + (e - q) * k / N) := by fun_prop
    refine (hc.continuousWithinAt (x := x) (s := Iio x)).tendsto.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT
      (show (k : ℝ) / N < x from (div_lt_iff₀ hp).mpr (by linarith))] with y hy
    have hlo := (div_lt_iff₀ hp).mp hy.1
    have hhi := mul_lt_mul_of_pos_right hy.2 hp
    have h : ⌊N * y⌋₊ = k := (Nat.floor_eq_iff (by nlinarith [Nat.cast_nonneg (α := ℝ) k])).mpr
      ⟨by linarith, by linarith⟩
    change _ = q * y + (e - q) * (⌊N * y⌋₊ : ℝ) / N
    rw [h]
  have hR : rightLim (micro e q n) x = q * x + (e - q) * i / N := by
    apply rightLim_eq_of_tendsto
    have hc : Continuous (fun y : ℝ => q * y + (e - q) * i / N) := by fun_prop
    refine (hc.continuousWithinAt (x := x) (s := Ioi x)).tendsto.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT
      (show x < ((i : ℝ) + 1) / N from (lt_div_iff₀ hp).mpr (by linarith))] with y hy
    have hlo := mul_lt_mul_of_pos_right hy.1 hp
    have hhi := (lt_div_iff₀ hp).mp hy.2
    have h : ⌊N * y⌋₊ = i := (Nat.floor_eq_iff (by nlinarith [Nat.cast_nonneg (α := ℝ) i])).mpr
      ⟨by linarith, by linarith⟩
    change _ = q * y + (e - q) * (⌊N * y⌋₊ : ℝ) / N
    rw [h]
  rw [jumpSize, hL, hR, hk]
  rw [show q * x + (e - q) * ((k : ℝ) + 1) / N -
    (q * x + (e - q) * k / N) = (e - q) / N by ring, abs_div, abs_of_pos hp]

private theorem jumpSize_zero {u : ℝ → ℝ} {x : ℝ} (h : ContinuousAt u x) :
    jumpSize u x = 0 := by
  rw [jumpSize, h.continuousWithinAt.leftLim_eq, h.continuousWithinAt.rightLim_eq]
  simp

theorem micro_jump_set (e q : ℝ) (hq : e ≠ q) (n : ℕ) :
    {x | x ∈ Ioo (0 : ℝ) 1 ∧ jumpSize (micro e q n) x ≠ 0} = ↑(crackNodes n) := by
  ext x
  refine ⟨fun h => ?_, fun hx => ⟨crackNodes_interior hx, ?_⟩⟩
  · by_contra hn
    exact h.2 (jumpSize_zero (micro_regular e q n h.1 hn).continuousAt)
  rw [micro_jump e q n hx]
  exact div_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr hq)) (by positivity)

theorem micro_error (e q : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |micro e q n x - e * x| ≤ |e - q| / (n + 1) := by
  let N : ℝ := n + 1
  have hp : 0 < N := by unfold N; positivity
  have he : micro e q n x - e * x = (e - q) * ((⌊N * x⌋₊ : ℝ) - N * x) / N := by
    unfold micro N
    field_simp
    ring
  have hl := Nat.floor_le (mul_nonneg hp.le hx)
  rw [he, abs_div, abs_of_pos hp, abs_mul, abs_of_nonpos (sub_nonpos.mpr hl)]
  apply div_le_div_of_nonneg_right _ hp.le
  exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [Nat.lt_floor_add_one (N * x)])

theorem micro_integrable (e q : ℝ) (n : ℕ) : Integrable (micro e q n) μ₁ := by
  have h : Monotone (fun x : ℝ => (⌊((n : ℝ) + 1) * x⌋₊ : ℝ)) := by
    intro x y hxy
    exact Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (by positivity)))
  have hi : Integrable (fun x : ℝ => (⌊((n : ℝ) + 1) * x⌋₊ : ℝ)) μ₁ :=
    (h.monotoneOn _).integrableOn_isCompact isCompact_Icc
  have hu : Integrable (fun x : ℝ => q * x) μ₁ :=
    (continuous_const.mul continuous_id).integrableOn_Icc
  exact hu.add ((hi.const_mul (e - q)).div_const _)

noncomputable def microL1 (e q : ℝ) (n : ℕ) : Lp ℝ 1 μ₁ :=
  (micro_integrable e q n).toL1 _

theorem micro_same (e : ℝ) (n : ℕ) : micro e e n = fun x => e * x := by
  ext x
  simp [micro]

theorem micro_L1_error (e q : ℝ) (n : ℕ) :
    ‖microL1 e q n - microL1 e e 0‖ ≤ |e - q| / (n + 1) := by
  unfold microL1
  rw [← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_eNorm,
    ← integral_norm_eq_lintegral_eNorm
      ((micro_integrable e q n).sub (micro_integrable e e 0)).aestronglyMeasurable]
  have hc : Integrable (fun _ => |e - q| / (n + 1 : ℝ)) μ₁ :=
    integrableOn_const measure_Icc_lt_top.ne
  apply le_trans (integral_mono_ae
    ((micro_integrable e q n).sub (micro_integrable e e 0)).norm hc ?_)
  · rw [setIntegral_const, Real.volume_real_Icc]
    simp
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Pi.sub_apply, Real.norm_eq_abs, micro_same]
  exact micro_error e q n hx.1

private theorem micro_scale (w : ℝ) :
    Tendsto (fun n : ℕ => w / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_const_nhds (x := w)).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))

/-- The convergence is in the norm of the quotient by a.e. equality. -/
theorem micro_L1 (e q : ℝ) : Tendsto (microL1 e q) atTop (𝓝 (microL1 e e 0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (micro_scale |e-q|)
    (fun _ => norm_nonneg _) (micro_L1_error e q)

noncomputable def pointCost (G f : ℝ) (u : ℝ → ℝ) (x : ℝ) :=
  if x ∈ Ioo (0 : ℝ) 1 then cohesive G f (jumpSize u x) else 0

/-- The elastic term and jump sum are used only with the regularity,
integrability and summability witnesses in SharpAdmissible. -/
noncomputable def sharpCost (E G f : ℝ) (u : ℝ → ℝ) :=
  (∫ x, E * deriv u x ^ 2 / 2 ∂μ₁) + ∑' x, pointCost G f u x

def SharpAdmissible (E G f : ℝ) (u : ℝ → ℝ) : Prop :=
  (∃ S : Finset ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, x ∉ S →
    ∃ q c : ℝ, u =ᶠ[𝓝 x] fun y => q * y + c) ∧
  Integrable (fun x => E * deriv u x ^ 2 / 2) μ₁ ∧ Summable (pointCost G f u)

private theorem micro_elastic_ae (E e q : ℝ) (n : ℕ) :
    (fun x => E * deriv (micro e q n) x ^ 2 / 2) =ᵐ[μ₁] fun _ => E * q ^ 2 / 2 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, (crackNodes n).countable_toSet.ae_notMem μ₁,
    (countable_singleton (0 : ℝ)).ae_notMem μ₁, (countable_singleton (1 : ℝ)).ae_notMem μ₁]
    with x hx hn h0 h1
  have hi : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h1⟩
  rw [(micro_regular e q n hi hn).deriv]

theorem micro_hasSum {G f : ℝ} (hG : 0 < G) (hf : 0 < f) (e q : ℝ) (n : ℕ) :
    HasSum (pointCost G f (micro e q n)) (n * cohesive G f (|e-q| / (n+1))) := by
  have he : ∑ x ∈ crackNodes n, pointCost G f (micro e q n) x =
      n * cohesive G f (|e-q| / (n+1)) := by
    rw [Finset.sum_congr rfl (g := fun _ => cohesive G f (|e-q| / (n+1))) ?_,
      Finset.sum_const, crackNodes_card, nsmul_eq_mul]
    intro x hx
    rw [pointCost, ite_eq_left (crackNodes_interior hx), micro_jump e q n hx]
  rw [← he]
  apply hasSum_sum_of_ne_finset_zero
  intro x hx
  unfold pointCost
  split
  · rename_i hi
    rw [jumpSize_zero (micro_regular e q n hi hx).continuousAt, cohesive,
      ite_eq_left (by positivity)]
    ring
  · rfl

theorem micro_sharp {G f : ℝ} (hG : 0 < G) (hf : 0 < f) (E e q : ℝ) (n : ℕ) :
    SharpAdmissible E G f (micro e q n) ∧
      sharpCost E G f (micro e q n) = E * q ^ 2 / 2 + n * cohesive G f (|e-q| / (n+1)) := by
  have hj := micro_hasSum hG hf e q n
  have hc : Integrable (fun _ => E * q ^ 2 / 2) μ₁ := integrableOn_const measure_Icc_lt_top.ne
  refine ⟨⟨⟨crackNodes n, fun _ hx hn => ⟨q, micro_affine_off e q n hx hn⟩⟩,
    hc.congr (micro_elastic_ae E e q n).symm, hj.summable⟩, ?_⟩
  rw [sharpCost, hj.tsum_eq, integral_congr_ae (micro_elastic_ae E e q n),
    setIntegral_const, Real.volume_real_Icc]
  simp



theorem micro_sharp_limit {G f : ℝ} (hG : 0 < G) (hf : 0 < f) (E e q : ℝ) :
    Tendsto (fun n => sharpCost E G f (micro e q n)) atTop
      (𝓝 (E * q ^ 2 / 2 + f * |e-q|)) := by
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (micro_scale 1)
  have h2 := (tendsto_const_nhds (x := f * |e-q|)).sub
    (micro_scale (f^2 * |e-q|^2 / (4*G)))
  have hl := (tendsto_const_nhds (x := E * q ^ 2 / 2)).add (h1.mul h2)
  rw [sub_zero, sub_zero, one_mul] at hl
  apply hl.congr'
  filter_upwards [(micro_scale |e-q|).eventually (gt_mem_nhds
    (show 0 < 2*G/f by positivity))] with n hn
  rw [(micro_sharp hG hf E e q n).2, cohesive, ite_eq_left hn.le]
  field_simp
  ring

/-- No appeal to Γ-convergence. These actual piecewise affine functions
converge in L¹ and have exactly the optimal relaxed density in the limit. -/
theorem micro_relaxation {E G f : ℝ} (hE : 0 < E) (hG : 0 < G) (hf : 0 < f) (e : ℝ) :
    let q := elasticPart E f e
    Tendsto (microL1 e q) atTop (𝓝 (microL1 e e 0)) ∧
    Tendsto (fun n => sharpCost E G f (micro e q n)) atTop (𝓝 (bulk E f e)) := by
  refine ⟨micro_L1 _ _, ?_⟩
  rw [← bulk_at_elasticPart hE]
  exact micro_sharp_limit hG hf _ _ _

/-- Every L¹ lower semicontinuous minorant of the classical energy, even
when tested only on finite piecewise affine maps, satisfies this upper bound. -/
theorem sharp_lsc_upper_affine {E G f : ℝ} (hE : 0 < E) (hG : 0 < G) (hf : 0 < f)
    {F : Field 1 → ℝ≥0∞} (hlsc : LowerSemicontinuous F)
    (hminor : ∀ u (hu : Integrable u (rod 1)), SharpAdmissible E G f u →
      F (hu.toL1 u) ≤ ENNReal.ofReal (sharpCost E G f u)) (e : ℝ) :
    F (microL1 e e 0) ≤ ENNReal.ofReal (bulk E f e) := by
  let q := elasticPart E f e
  obtain ⟨h1,h2⟩ := micro_relaxation hE hG hf e
  by_contra! hn
  obtain ⟨c,hlo,hhi⟩ := exists_between hn
  obtain ⟨n,hc,hd⟩ := ((h1.eventually (hlsc _ c hhi)).and
    ((ENNReal.tendsto_ofReal h2).eventually (gt_mem_nhds hlo))).exists
  exact hd.not_ge (hc.le.trans (hminor _ (micro_integrable e q n) (micro_sharp hG hf E e q n).1))

/-- No extension of the engineering energy agreeing on finite piecewise
affine tests can be L¹ lower semicontinuous. The contradiction occurs
already at each prescribed affine strain above the strength threshold. -/
theorem sharp_not_lsc {E G f e : ℝ} (hE : 0 < E) (hG : 0 < G) (hf : 0 < f)
    (he : f / E < |e|) (F : Field 1 → ℝ≥0∞)
    (hagrees : ∀ u (hu : Integrable u (rod 1)), SharpAdmissible E G f u →
      F (hu.toL1 u) = ENNReal.ofReal (sharpCost E G f u)) :
    ¬LowerSemicontinuous F := by
  intro hlsc
  have h := sharp_lsc_upper_affine hE hG hf hlsc
    (fun u hu had => (hagrees u hu had).le) e
  unfold microL1 at h
  rw [hagrees _ _ (micro_sharp hG hf E e e 0).1, (micro_sharp hG hf E e e 0).2] at h
  simp only [Nat.cast_zero, zero_mul, add_zero] at h
  have hn : e ≠ 0 := abs_pos.mp ((div_pos hf hE).trans he)
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    ((bulk_lt_elastic_iff hE hf e).mpr he) |>.not_ge h



/-- A specific state on any finite rod, represented by u(x)=e*x and constant v. -/
noncomputable def uniformState (L e v : ℝ) : State L :=
  (Integrable.toL1 (fun x => e * x) (continuous_const.mul continuous_id).integrableOn_Icc,
    Integrable.toL1 (fun _ => v) (integrable_const _))

theorem uniformState_tendsto {v : ℕ → ℝ} {a : ℝ} (L e : ℝ)
    (h : Tendsto v atTop (𝓝 a)) :
    Tendsto (fun n => uniformState L e (v n)) atTop (𝓝 (uniformState L e a)) := by
  refine tendsto_const_nhds.prodMk_nhds ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hl := ((h.sub (tendsto_const_nhds (x := a))).norm).const_mul
    (volume.real (Icc 0 L))
  rw [sub_self, norm_zero, mul_zero] at hl
  apply hl.congr
  intro n
  rw [← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_eNorm,
    ← integral_norm_eq_lintegral_eNorm
      (((integrable_const (v n) (μ := rod L))).sub (integrable_const a)).aestronglyMeasurable]
  simp only [Pi.sub_apply, rod, setIntegral_const, smul_eq_mul]

private theorem uniform_deriv (e x : ℝ) :
    deriv (fun t => e * t) x = e := by
  simp

theorem uniform_represents {v : ℝ} (L e : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
    Represents (uniformState L e v) (fun x => e * x, fun _ => v) := by
  refine ⟨⟨fun _ _ => hv, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have hc : ContDiff ℝ 1 (fun x : ℝ => e * x) := by fun_prop
    exact hc.contDiffOn.absolutelyContinuousOnInterval
  · exact (contDiff_const (c := v)).contDiffOn.absolutelyContinuousOnInterval
  · simp only [uniform_deriv]
    exact intervalIntegrable_const
  · simp only [deriv_const]
    exact intervalIntegrable_const
  · have h : Integrable (fun x => e * x) (rod L) :=
      (continuous_const.mul continuous_id).integrableOn_Icc
    exact h.coeFn_toL1.symm
  · exact (integrable_const (μ := rod L) v).coeFn_toL1.symm

open Real

/-- Prescribe an excess compliance r by a uniform phase perturbation.
It vanishes as b tends to zero when the scaling A has a positive limit. -/
noncomputable def uniformIntegrity (b A r : ℝ) := √(A / (A + b * r))

theorem uniformIntegrity_mem {b A r : ℝ} (hb : 0 < b) (hA : 0 < A) (hr : 0 ≤ r) :
    uniformIntegrity b A r ∈ Icc (0 : ℝ) 1 := by
  have h : A / (A + b * r) ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
  exact ⟨sqrt_nonneg _, (sqrt_le_sqrt h).trans_eq sqrt_one⟩

theorem uniform_phase {L b A r : ℝ} (hL : 0 < L)
    (hb : 0 < b) (hA : 0 < A) (hr : 0 ≤ r) (E G e : ℝ) :
    phase E G b A (uniformState L e (uniformIntegrity b A r)) =
      ENNReal.ofReal (L * (E * e ^ 2 / (2 * (1 + r)) + G / π * (r / (A + b * r)))) := by
  rw [phase_eval hL (uniform_represents L e (uniformIntegrity_mem hb hA hr))]
  unfold raw
  have hi : uniformIntegrity b A r ^ 2 = A / (A + b * r) := sq_sqrt (by positivity)
  have hs : 1 - uniformIntegrity b A r ^ 2 = b * r / (A + b * r) := by
    rw [hi]
    field_simp
    ring
  have ho : weight b A (uniformIntegrity b A r) = 1 / (1 + r) := by
    unfold weight
    rw [hs, hi]
    field_simp
  have hd (x : ℝ) : density E G b A (fun t => e * t) (fun _ => uniformIntegrity b A r) x =
      E * e ^ 2 / (2 * (1 + r)) + G / π * (r / (A + b * r)) := by
    unfold density
    rw [uniform_deriv, deriv_const]
    unfold weight at ho
    rw [ho, hs]
    field_simp
    ring
  simp only [hd, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Scalar minimization of the limiting uniform-damage density. -/
theorem uniform_optimal {E G f : ℝ} (hE : 0 < E) (hG : 0 < G) (hf : 0 < f) (e : ℝ) :
    let r := max (E * |e| / f - 1) 0
    E * e ^ 2 / (2 * (1 + r)) + G / π * (r / (2 * E * G / (π * f ^ 2))) =
      bulk E f e := by
  dsimp only
  rw [bulk]
  split
  · rename_i he
    have h : E * |e| / f ≤ 1 := (div_le_one hf).mpr
      ((mul_comm E _).trans_le ((le_div_iff₀ hE).mp he))
    rw [max_eq_right (sub_nonpos.mpr h)]
    simp
  · rename_i he
    have hp := (div_pos hf hE).trans (lt_of_not_ge he)
    have h : 1 < E * |e| / f := (one_lt_div hf).mpr
      (((div_lt_iff₀ hE).mp (lt_of_not_ge he)).trans_eq (mul_comm _ _))
    rw [max_eq_left (sub_pos.mpr h).le, add_sub_cancel,
      ← sq_abs e]
    field_simp
    ring

/-- Genuine L¹×L¹ recovery in the original functional, without imposing
an intact trace at the ends. A_n=b_n a₀,n need only converge. -/
theorem affine_recovery {L E G f : ℝ} {b A : ℕ → ℝ}
    (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hf : 0 < f)
    (hb : ∀ n, 0 < b n) (hA : ∀ n, 0 < A n)
    (hb0 : Tendsto b atTop (𝓝 0))
    (ht : Tendsto A atTop (𝓝 (2 * E * G / (π * f ^ 2)))) (e : ℝ) :
    let r := max (E * |e| / f - 1) 0
    let P := fun n => uniformState L e (uniformIntegrity (b n) (A n) r)
    Tendsto P atTop (𝓝 (uniformState L e 1)) ∧
    Tendsto (fun n => phase E G (b n) (A n) (P n)) atTop
      (𝓝 (ENNReal.ofReal (L * bulk E f e))) := by
  intro r P
  have hr : 0 ≤ r := le_max_right _ _
  have hp : 0 < 2 * E * G / (π * f ^ 2) := by positivity
  have hu := ht.add (hb0.mul_const r)
  rw [zero_mul, add_zero] at hu
  constructor
  · have hv := (ht.div hu hp.ne').sqrt
    rw [div_self hp.ne', sqrt_one] at hv
    exact uniformState_tendsto L e hv
  have hw := ((tendsto_const_nhds (x := E * e ^ 2 / (2 * (1 + r)))).add
    (((tendsto_const_nhds (x := r)).div hu hp.ne').const_mul (G / π))).const_mul L
  rw [uniform_optimal hE hG hf e] at hw
  exact (ENNReal.tendsto_ofReal hw).congr fun n =>
    (uniform_phase hL (hb n) (hA n) hr E G e).symm

end LeanPF.Gamma
