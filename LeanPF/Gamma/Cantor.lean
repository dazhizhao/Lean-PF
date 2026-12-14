module

public import LeanPF.Gamma.Microcracks
public import LeanPF.Gamma.Distortion

/-! # Densities on affine fields and singular continuous staircase functions -/

@[expose] public section
namespace LeanPF.Gamma
open Real Set Filter MeasureTheory
open scoped ENNReal Topology

variable {L E G A : ℝ} {S : Set ℝ}

private theorem affine_partition_lower (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (e : ℝ) {u : ℝ → ℝ} (hu : ∀ᵐ t ∂rod L, u t = e * t) (hs : ∀ᵐ t ∂rod L, t ∈ S) :
    ENNReal.ofReal (L * bulk E (strength E G A) e) ≤ variationCost L E G A u S := by
  by_cases hf : variationCost L E G A u S = ∞
  · rw [hf]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hf]
  by_contra! h
  let V := (variationCost L E G A u S).toReal
  let f := strength E G A
  have hp := effective_strength_pos hE hG hA
  have ht : V / L < bulk E f e := (div_lt_iff₀ hL).mpr (by rw [mul_comm]; exact h)
  obtain ⟨q,hq,hq'⟩ := exists_between ht
  have hq₀ := lt_of_le_of_lt (div_nonneg ENNReal.toReal_nonneg hL.le) hq
  have hv := (div_lt_iff₀ hL).mp hq
  have he : f ^ 2 = 2 * E * G / (π * A) := sq_sqrt (by positivity)
  have hc := (physical_bulk_limit hE hG hA hp he e).eventually (lt_mem_nhds hq')
  obtain ⟨δ,hδ,hs'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hc
  let ε := min δ ((q * L - V) / (2 * q))
  have hε : 0 < ε := lt_min hδ (div_pos (sub_pos.mpr hv) (by positivity))
  obtain ⟨P,hl,hr,step⟩ := fine_grid hL
    (S := {t | t ∈ S ∧ u t = e * t}) (hs.and hu) ε hε
  let R : Grid L S := ⟨P.n, P.x, P.inside, fun i hi => (P.good i hi).1, P.step⟩
  have hsup : P.bill E G A u ≤ V := (ENNReal.ofReal_le_iff_le_toReal hf).mp
    (le_iSup (fun Q : Grid L S => ENNReal.ofReal (Q.bill E G A u)) R)
  have hsum : ∑ i ∈ Finset.range P.n, (q * P.x (i + 1) - q * P.x i) ≤ P.bill E G A u := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hlen := sub_pos.mpr (P.step i hi')
    have hcell : q < G * cost ((P.x (i + 1) - P.x i) / (π * A))
        (f * |e * (P.x (i + 1) - P.x i)| / (2 * G)) / (P.x (i + 1) - P.x i) :=
      hs' ⟨hlen, (step i hi').trans_le (min_le_left _ _)⟩
    rw [fee, (P.good i hi'.le).2, (P.good _ hi').2, ← mul_sub, ← mul_sub]
    exact ((lt_div_iff₀ hlen).mp hcell).le
  rw [Finset.sum_range_sub (fun i => q * P.x i)] at hsum
  have h₁ := hl.trans_le (min_le_right _ _)
  have h₂ := hr.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h₁ h₂
  linarith only [h₁,h₂,hsum,hsup]

/-- Equality of the essential partition functional with the relaxed
bulk energy on all affine tensile and compressive displacements. -/
theorem target_affine (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) (e : ℝ) :
    target E G A (uniformState L e 1) =
      ENNReal.ofReal (L * bulk E (strength E G A) e) := by
  have hv := uniform_represents L e (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  apply le_antisymm
  · let b := fun n : ℕ => 1 / ((n : ℝ) + 1)
    have hb : ∀ n, 0 < b n := by intro; unfold b; positivity
    have hb0 : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hp := effective_strength_pos hE hG hA
    have he : 2 * E * G / (π * strength E G A ^ 2) = A := by
      rw [strength, sq_sqrt (by positivity)]
      field_simp
    have ht := tendsto_const_nhds (x := A) (f := (atTop : Filter ℕ))
    obtain ⟨hc,hl⟩ := affine_recovery hL hE hG hp hb (fun _ => hA) hb0 (by rwa [he]) e
    exact (gamma_liminf hL hE hG hA hb (fun _ => hA) hb0 ht hc).trans_eq hl.liminf_eq
  have hh : ∀ᵐ t ∂rod L, (uniformState L e 1).2 t = 1 := hv.2.2.symm
  rw [target, ite_eq_left hh, partition]
  exact le_iInf fun H => affine_partition_lower hL hE hG hA e hv.2.1.symm H.2



variable {u : ℝ → ℝ} {f K δ : ℝ}

/-- A measurable upper bound for the per-length loss when pricing a
singular monotone displacement by small cells. The numerator uses the
entire centred interval of radius h, but the denominator is h. -/
noncomputable def slopeCap (u : ℝ → ℝ) (f K δ x : ℝ) :=
  sSup ((fun h => min K (f * (u (x+h) - u (x-h)) / h)) '' Ioc (0 : ℝ) δ)

private theorem cap_majorizes (u : ℝ → ℝ) (f K x : ℝ) {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) δ) :
    min K (f * (u (x+h) - u (x-h)) / h) ≤ slopeCap u f K δ x := by
  apply le_csSup _ (mem_image_of_mem _ hh)
  refine ⟨K, ?_⟩
  rintro _ ⟨_,_,rfl⟩
  exact min_le_left _ _

theorem slopeCap_range (hm : Monotone u) (hf : 0 < f) (hK : 0 < K) (hδ : 0 < δ) (x : ℝ) :
    slopeCap u f K δ x ∈ Icc (0 : ℝ) K := by
  constructor
  · apply le_trans _ (cap_majorizes u f K x (right_mem_Ioc.mpr hδ))
    exact le_min hK.le (div_nonneg (mul_nonneg hf.le (sub_nonneg.mpr (hm (by linarith)))) hδ.le)
  · apply csSup_le ⟨_, mem_image_of_mem _ (right_mem_Ioc.mpr hδ)⟩
    rintro _ ⟨_,_,rfl⟩
    exact min_le_left _ _

theorem slopeCap_lsc (hu : Continuous u) (f K : ℝ) (hδ : 0 < δ) :
    LowerSemicontinuous (slopeCap u f K δ) := by
  intro x z hz
  obtain ⟨_,⟨h,hh,rfl⟩,hlt⟩ := exists_lt_of_lt_csSup
    (show ((fun h => min K (f * (u (x+h) - u (x-h)) / h)) '' Ioc (0 : ℝ) δ).Nonempty from
      ⟨_,mem_image_of_mem _ (right_mem_Ioc.mpr hδ)⟩) hz
  have hc : Continuous (fun x => min K (f * (u (x+h) - u (x-h)) / h)) := by fun_prop
  filter_upwards [(hc.tendsto x).eventually (lt_mem_nhds hlt)] with y hy
  exact hy.trans_le (cap_majorizes _ _ _ _ hh)

private theorem cap_integrable (hu : Continuous u) (hm : Monotone u) (hf : 0 < f)
    (hK : 0 < K) (hδ : 0 < δ) (a d : ℝ) :
    IntervalIntegrable (slopeCap u f K δ) volume a d := by
  apply IntegrableOn.intervalIntegrable
  have hk : Integrable (fun _ => K) (volume.restrict (uIcc a d)) :=
    integrableOn_const measure_Icc_lt_top.ne
  refine hk.mono'
    (slopeCap_lsc hu f K hδ).measurable.aestronglyMeasurable ?_
  filter_upwards with x
  have hr := slopeCap_range hm hf hK hδ x
  rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact hr.2

theorem slopeCap_vanishes (hm : Monotone u) (hf : 0 < f) (hK : 0 < K)
    {x : ℝ} (hd : HasDerivAt u 0 x)
    {δ : ℕ → ℝ} (hp : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => slopeCap u f K (δ n) x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr,hd'⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO_nhds_zero.mp hd).def
      (show 0 < ε / (4 * f) by positivity))
  simp only [smul_zero, sub_zero, Real.norm_eq_abs, Real.dist_eq] at hd'
  filter_upwards [hδ.eventually (gt_mem_nhds hr)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (slopeCap_range hm hf hK (hp n) x).1]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply csSup_le ⟨_, mem_image_of_mem _ (right_mem_Ioc.mpr (hp n))⟩
  rintro _ ⟨t, ht, rfl⟩
  have ht' : |t| < r := by rw [abs_of_pos ht.1]; exact ht.2.trans_lt hn
  have h₁ := (abs_le.mp (hd' ht')).2
  have h₂ := (abs_le.mp (hd' (show |-t| < r by rwa [abs_neg]))).1
  rw [abs_neg, abs_of_pos ht.1, ← sub_eq_add_neg] at h₂
  rw [abs_of_pos ht.1] at h₁
  apply (min_le_right _ _).trans
  rw [div_le_iff₀ ht.1]
  field_simp at h₁ h₂
  linarith

theorem slopeCap_integral (hL : 0 < L) (hu : Continuous u) (hm : Monotone u)
    (hf : 0 < f) (hK : 0 < K) (hd : ∀ᵐ x ∂rod L, HasDerivAt u 0 x)
    {δ : ℕ → ℝ} (hp : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in (0 : ℝ)..L, slopeCap u f K (δ n) x) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := rod L)
    (F := fun n => slopeCap u f K (δ n)) (f := fun _ => 0) (fun _ => K)
    (fun n => (slopeCap_lsc hu f K (hp n)).measurable.aestronglyMeasurable)
    (integrable_const _) (by
      intro n
      filter_upwards with x
      have hr := slopeCap_range hm hf hK (hp n) x
      rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
      exact hr.2) (by
      filter_upwards [hd] with x hx using slopeCap_vanishes hm hf hK hx hp hδ)
  rw [integral_zero] at h
  apply h.congr
  intro n
  rw [intervalIntegral.integral_of_le hL.le, setIntegral_congr_set Ioc_ae_eq_Icc]



private theorem staircase_fee_upper (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    {a d U V : ℝ} (had : a < d) (h : U ≤ V) :
    fee E G A a d U V ≤ strength E G A * (V - U) := by
  let f := strength E G A
  have hf := effective_strength_pos hE hG hA
  have hp : 0 ≤ f * |V-U| / (2 * G) := by unfold f; positivity
  have hs := (sub_nonneg.mp (cost_surface_error
    (div_pos (sub_pos.mpr had) (by positivity : 0 < π * A)) hp).1).trans
      (surface_increment le_rfl hp)
  rw [surface_zero, zero_add, sub_zero] at hs
  apply (mul_le_mul_of_nonneg_left hs hG.le).trans_eq
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  unfold f
  field_simp

private theorem staircase_fee_lower (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    {a d : ℝ} (had : a < d) (hu : Continuous u) (hm : Monotone u)
    (hstep : d - a ≤ δ) (hosc : u d - u a ≤ δ) :
    let f := strength E G A
    (f - f^2 / (4 * G) * δ) * (u d - u a) ≤ fee E G A a d (u a) (u d) +
      ∫ x in a..d, slopeCap u f (G / (π * A)) δ x := by
  intro f
  let w := u d - u a
  let K := G / (π * A)
  let s := f * w / (2 * G)
  have hf : 0 < f := effective_strength_pos hE hG hA
  have hK : 0 < K := by unfold K; positivity
  have hw : 0 ≤ w := sub_nonneg.mpr (hm had.le)
  have hs : 0 ≤ s := by unfold s; positivity
  have hd := sub_pos.mpr had
  have hδ := hd.trans_le hstep
  have hcap : (d-a) * min K (f * w / (d-a)) ≤
      ∫ x in a..d, slopeCap u f K δ x := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on had.le intervalIntegrable_const
      (cap_integrable hu hm hf hK hδ a d)
    intro t ht
    apply le_trans _ (cap_majorizes u f K t (show d-a ∈ Ioc (0:ℝ) δ from ⟨hd,hstep⟩))
    exact min_le_min le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub (hm (by linarith [ht.1])) (hm (by linarith [ht.2]))) hf.le) hd.le)
  have hsmall : (f - f^2 / (4 * G) * δ) * w ≤ f * w - f^2 / (4 * G) * w^2 := by
    linarith only [mul_le_mul_of_nonneg_left (show w ≤ δ from hosc)
      (by positivity : 0 ≤ f^2 / (4*G) * w)]
  apply hsmall.trans
  apply le_trans _ (add_le_add le_rfl hcap)
  rcases le_total K (f * w / (d-a)) with h | h
  · rw [min_eq_left h]
    have hq : 2 * s - s ^ 2 ≤ surface s := by
      rcases le_total 1 s with h' | h'
      · rw [surface_saturated h']
        linarith [sq_nonneg (1 - s)]
      rw [surface_quadratic h']
      linarith
    have ht := (cost_surface_error (div_pos hd (by positivity : 0 < π*A)) hs).2
    rw [fee, abs_of_nonneg hw]
    change _ ≤ G * cost ((d-a)/(π*A)) s + (d-a) * K
    rw [show f * w - f^2 / (4 * G) * w^2 = G * (2 * s - s ^ 2) by unfold s; field_simp; ring]
    rw [show (d-a) * K = G * ((d-a)/(π*A)) by unfold K; ring]
    linarith only [mul_le_mul_of_nonneg_left hq hG.le, mul_le_mul_of_nonneg_left ht hG.le]
  · rw [min_eq_right h, mul_div_cancel₀ _ hd.ne']
    exact (sub_le_self _ (by positivity)).trans
      (le_add_of_nonneg_left (fee_nonneg hE hG hA had _ _))

private theorem staircase_grid_lower (hE : 0 < E) (hG : 0 < G)
    (hA : 0 < A) (hu : Continuous u) (hm : Monotone u) (P : Grid L S)
    (hδ : 0 < δ) (hstep : ∀ i < P.n, P.x (i + 1) - P.x i ≤ δ)
    (hosc : ∀ i < P.n, u (P.x (i + 1)) - u (P.x i) ≤ δ) :
    let f := strength E G A
    (f - f^2 / (4*G) * δ) * (u (P.x P.n) - u (P.x 0)) ≤ P.bill E G A u +
      ∫ x in (0 : ℝ)..L, slopeCap u f (G / (π*A)) δ x := by
  intro f
  have hf : 0 < f := effective_strength_pos hE hG hA
  have hK : 0 < G / (π*A) := by positivity
  have hsum := Finset.sum_le_sum (s := Finset.range P.n) fun i hi =>
    staircase_fee_lower hE hG hA (P.step i (Finset.mem_range.mp hi)) hu hm
      (hstep i (Finset.mem_range.mp hi)) (hosc i (Finset.mem_range.mp hi))
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => u (P.x i)),
    Finset.sum_add_distrib, intervalIntegral.sum_integral_adjacent_intervals
      (fun i _ => cap_integrable hu hm hf hK hδ (P.x i) (P.x (i + 1)))] at hsum
  apply hsum.trans
  apply add_le_add le_rfl
  have hx (i : ℕ) (hi : i ≤ P.n) : P.x 0 ≤ P.x i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (ih (by omega)).trans (P.step i hi).le
  exact intervalIntegral.integral_mono_interval (P.inside 0 (Nat.zero_le _)).1.le (hx _ le_rfl)
    (P.inside _ le_rfl).2.le (.of_forall fun t => (slopeCap_range hm hf hK hδ t).1)
    (cap_integrable hu hm hf hK hδ 0 L)



private theorem staircase_mesh (hL : 0 < L) (hs : ∀ᵐ t ∂rod L, t ∈ S)
    (hu : Continuous u) (hδ : 0 < δ) :
    ∃ P : Grid L S, P.x 0 < δ ∧ L - P.x P.n < δ ∧
      (∀ i < P.n, P.x (i + 1) - P.x i ≤ δ) ∧
      (∀ i < P.n, u (P.x (i + 1)) - u (P.x i) ≤ δ) := by
  obtain ⟨ε,hε,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hu.continuousOn (s := Icc 0 L))) δ hδ
  obtain ⟨P,h₁,h₂,h₃⟩ := fine_grid hL hs (min ε δ) (lt_min hε hδ)
  refine ⟨P, h₁.trans_le (min_le_right _ _), h₂.trans_le (min_le_right _ _),
    fun i hi => (h₃ i hi).le.trans (min_le_right _ _), ?_⟩
  intro i hi
  have hd : dist (P.x (i + 1)) (P.x i) < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (P.step i hi))]
    exact (h₃ i hi).trans_le (min_le_left _ _)
  have h' := h _ (Ioo_subset_Icc_self (P.inside _ hi)) _
    (Ioo_subset_Icc_self (P.inside i hi.le)) hd
  rw [Real.dist_eq] at h'
  exact (le_abs_self _).trans h'.le

private theorem staircase_partition_lower (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hA : 0 < A) (hu : Continuous u) (hm : Monotone u)
    (hd : ∀ᵐ t ∂rod L, HasDerivAt u 0 t) {w : ℝ → ℝ} (hw : ∀ᵐ t ∂rod L, w t = u t)
    (hs : ∀ᵐ t ∂rod L, t ∈ S) :
    ENNReal.ofReal (strength E G A * (u L - u 0)) ≤ variationCost L E G A w S := by
  by_cases hf : variationCost L E G A w S = ∞
  · rw [hf]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hf]
  let D := {x | x ∈ S ∧ w x = u x}
  have hD : ∀ᵐ x ∂rod L, x ∈ D := hs.and hw
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  choose P hl hr hstep hosc using fun n => staircase_mesh hL hD hu (hp n)
  have h₀ : Tendsto (fun n => (P n).x 0) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
      (fun n => ((P n).inside 0 (Nat.zero_le _)).1.le) (fun n => (hl n).le)
  have hv : Tendsto (fun n => (P n).x (P n).n) atTop (𝓝 L) := by
    have h := hδ.const_sub L
    rw [sub_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun n => by dsimp; linarith [hr n]) (fun n => ((P n).inside _ le_rfl).2.le)
  have hΔ := ((hu.tendsto L).comp hv).sub ((hu.tendsto 0).comp h₀)
  let f := strength E G A
  have hq := (hδ.const_mul (f ^ 2 / (4 * G))).const_sub f
  rw [mul_zero, sub_zero] at hq
  have hint := slopeCap_integral hL hu hm (effective_strength_pos hE hG hA)
    (show 0 < G / (π * A) by positivity) hd hp hδ
  have hlim := (hq.mul hΔ).sub hint
  rw [sub_zero] at hlim
  apply le_of_tendsto' hlim
  intro n
  let R : Grid L S := ⟨(P n).n, (P n).x, (P n).inside,
    fun i hi => ((P n).good i hi).1, (P n).step⟩
  have hbill : (P n).bill E G A u = R.bill E G A w := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [R, ((P n).good i hi'.le).2, ((P n).good _ hi').2]
  have hsup : R.bill E G A w ≤ (variationCost L E G A w S).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hf).mp
      (le_iSup (fun Q : Grid L S => ENNReal.ofReal (Q.bill E G A w)) R)
  exact (sub_le_iff_le_add.mpr (staircase_grid_lower hE hG hA hu hm (P n) (hp n)
    (hstep n) (hosc n))).trans (hbill.trans_le hsup)

/-- Continuous singular monotone displacements, including the Cantor staircase.
The a.e. derivative is zero. No prescribed discrete self-similarity or support
cover is needed. The equality uses the genuine L¹ class and the charged increment. -/
theorem partition_staircase (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hu : Continuous u) (hm : Monotone u) (hd : ∀ᵐ t ∂rod L, HasDerivAt u 0 t)
    {p : Field L} (hp : ∀ᵐ t ∂rod L, p t = u t) :
    partition E G A p = ENNReal.ofReal (strength E G A * (u L - u 0)) := by
  apply le_antisymm
  · let D := {t | p t = u t}
    refine iInf_le_of_le (⟨D,hp⟩ : {s : Set ℝ // ∀ᵐ x ∂rod L, x ∈ s}) ?_
    apply iSup_le
    intro P
    apply ENNReal.ofReal_le_ofReal
    let f := strength E G A
    have hsum : P.bill E G A p ≤ ∑ i ∈ Finset.range P.n,
        (f * u (P.x (i + 1)) - f * u (P.x i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [show p (P.x i) = u (P.x i) from P.good i h.le,
        show p (P.x (i + 1)) = u (P.x (i + 1)) from P.good _ h, ← mul_sub]
      exact staircase_fee_upper hE hG hA (P.step i h) (hm (P.step i h).le)
    rw [Finset.sum_range_sub (fun i => f * u (P.x i)), ← mul_sub] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub (hm (P.inside _ le_rfl).2.le) (hm (P.inside 0 (Nat.zero_le _)).1.le))
      (effective_strength_pos hE hG hA).le)
  exact le_iInf fun S => staircase_partition_lower hL hE hG hA hu hm hd hp S.2

theorem target_staircase (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hu : Continuous u) (hm : Monotone u) (hd : ∀ᵐ t ∂rod L, HasDerivAt u 0 t)
    {p : State L} (hp : ∀ᵐ t ∂rod L, p.1 t = u t) (hv : ∀ᵐ t ∂rod L, p.2 t = 1) :
    target E G A p = ENNReal.ofReal (strength E G A * (u L - u 0)) := by
  rw [target, ite_eq_left hv]
  exact partition_staircase hL hE hG hA hu hm hd hp



/-- Piecewise affine approximations of the middle-thirds Cantor staircase,
continued by zero on the left and by one on the right. -/
noncomputable def cantorApprox : ℕ → ℝ → ℝ
  | 0, x => min 1 (max x 0)
  | n+1, x => (cantorApprox n (3 * x) + cantorApprox n (3*x - 2)) / 2

private theorem approx_regular (n : ℕ) :
    Continuous (cantorApprox n) ∧ Monotone (cantorApprox n) ∧
    (∀ x ≤ 0, cantorApprox n x = 0) ∧ (∀ x ≥ 1, cantorApprox n x = 1) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Continuous (fun x : ℝ => min 1 (max x 0))
      fun_prop
    · intro x y h
      exact min_le_min le_rfl (max_le_max h le_rfl)
    · intro x h
      simp [cantorApprox, max_eq_right h]
    intro x h
    exact min_eq_left (h.trans (le_max_left _ _))
  | succ n ih =>
    obtain ⟨hc,hm,hl,hr⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Continuous (fun x => (cantorApprox n (3 * x) + cantorApprox n (3*x - 2)) / 2)
      fun_prop
    · intro x y h
      rw [cantorApprox, cantorApprox]
      exact div_le_div_of_nonneg_right (add_le_add (hm (by linarith)) (hm (by linarith)))
        (by norm_num)
    · intro x h
      rw [cantorApprox, hl _ (by linarith), hl _ (by linarith)]
      norm_num
    intro x h
    rw [cantorApprox, hr _ (by linarith), hr _ (by linarith)]
    norm_num

private theorem approx_contraction (n m k : ℕ) (hn : k ≤ n) (hm : k ≤ m) (x : ℝ) :
    dist (cantorApprox n x) (cantorApprox m x) ≤ (1 / 2 : ℝ)^k := by
  rw [Real.dist_eq]
  induction k generalizing n m x with
  | zero =>
    have hb (j : ℕ) : cantorApprox j x ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨_,h,hl,hr⟩ := approx_regular j
      rw [← hl 0 le_rfl, ← hr 1 le_rfl]
      rcases le_total x 0 with h' | h'
      · rw [hl x h', hl 0 le_rfl, hr 1 le_rfl]; simp
      rcases le_total 1 x with h'' | h''
      · rw [hr x h'', hl 0 le_rfl, hr 1 le_rfl]; simp
      exact ⟨h h', h h''⟩
    rw [pow_zero, abs_le]
    constructor <;> linarith [(hb n).1,(hb n).2,(hb m).1,(hb m).2]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        have hh := ih n m (by omega) (by omega)
        rw [cantorApprox, cantorApprox, pow_succ, abs_le]
        rcases le_total (3*x - 2) 0 with h | h
        · rw [(approx_regular n).2.2.1 _ h, (approx_regular m).2.2.1 _ h]
          constructor <;> linarith [(abs_le.mp (hh (3 * x))).1,(abs_le.mp (hh (3 * x))).2]
        have hi : 1 ≤ 3*x := by linarith
        rw [(approx_regular n).2.2.2 _ hi, (approx_regular m).2.2.2 _ hi]
        constructor <;> linarith [(abs_le.mp (hh (3 * x - 2))).1,(abs_le.mp (hh (3 * x - 2))).2]

noncomputable def cantorStaircase (x : ℝ) := limUnder atTop (fun n => cantorApprox n x)

theorem cantor_limit (x : ℝ) :
    Tendsto (fun n => cantorApprox n x) atTop (𝓝 (cantorStaircase x)) := by
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
  have h : CauchySeq (fun n => cantorApprox n x) := cauchySeq_of_le_tendsto_0 _
    (fun n m k hn hm => approx_contraction n m k hn hm x) h₀
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete h
  rwa [cantorStaircase, hv.limUnder_eq]

theorem cantor_uniform : TendstoUniformly cantorApprox cantorStaircase atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
  filter_upwards [h₀.eventually (gt_mem_nhds hε)] with n hn
  intro x
  apply lt_of_le_of_lt _ hn
  apply le_of_tendsto ((cantor_limit x).dist (tendsto_const_nhds (x := cantorApprox n x)))
  filter_upwards [eventually_ge_atTop n] with m hm using approx_contraction m n n hm le_rfl x

theorem cantor_continuous : Continuous cantorStaircase :=
  cantor_uniform.continuous (Eventually.of_forall fun n => (approx_regular n).1).frequently

theorem cantor_monotone : Monotone cantorStaircase :=
  fun x y h => le_of_tendsto_of_tendsto' (cantor_limit x) (cantor_limit y)
    fun n => (approx_regular n).2.1 h

theorem cantor_left {x : ℝ} (hx : x ≤ 0) : cantorStaircase x = 0 :=
  tendsto_nhds_unique (cantor_limit x)
    (tendsto_const_nhds.congr (fun n => ((approx_regular n).2.2.1 x hx).symm))

theorem cantor_right {x : ℝ} (hx : 1 ≤ x) : cantorStaircase x = 1 :=
  tendsto_nhds_unique (cantor_limit x)
    (tendsto_const_nhds.congr (fun n => ((approx_regular n).2.2.2 x hx).symm))

theorem cantor_fixed (x : ℝ) :
    cantorStaircase x = (cantorStaircase (3 * x) + cantorStaircase (3 * x - 2)) / 2 := by
  apply tendsto_nhds_unique ((cantor_limit x).comp (tendsto_add_atTop_nat 1))
  exact (((cantor_limit (3 * x)).add (cantor_limit (3 * x - 2))).div_const 2).congr
    (fun n => by simp only [Function.comp_apply, cantorApprox])



private theorem cantor_deriv_recursive {x : ℝ} (ha : HasDerivAt cantorStaircase 0 (3 * x))
    (hb : HasDerivAt cantorStaircase 0 (3 * x - 2)) : HasDerivAt cantorStaircase 0 x := by
  have hx := (hasDerivAt_id' x).const_mul 3
  have h := (((ha.comp (h := fun y => 3*y) x hx).add
    (hb.comp (h := fun y => 3*y-2) x (hx.sub_const 2))).div_const 2)
  simp only [zero_mul, add_zero, zero_div] at h
  exact h.congr_of_eventuallyEq (.of_forall cantor_fixed)

/-- The exceptional set lies in [0,1] and in two copies of itself scaled
by 1/3. This gives the zero derivative a.e. without a choice of expansion
at ternary rationals. No measurability of the exceptional set is required. -/
theorem cantor_deriv_ae : ∀ᵐ t : ℝ, HasDerivAt cantorStaircase 0 t := by
  let N := {t | ¬HasDerivAt cantorStaircase 0 t}
  have hsub : N ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    constructor
    · by_contra! h
      apply hx
      apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with t ht using cantor_left ht.le
    · by_contra! h
      apply hx
      apply (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h] with t ht using cantor_right ht.le
  have hfin : volume N ≠ ∞ := ((measure_mono hsub).trans_lt measure_Icc_lt_top).ne
  let T := fun x : ℝ => 3*x
  let R := fun x : ℝ => x + -2
  have cover : N ⊆ T ⁻¹' N ∪ T ⁻¹' (R ⁻¹' N) := by
    intro x hx
    by_contra h
    have ha : HasDerivAt cantorStaircase 0 (3 * x) := by
      by_contra h'
      exact h (Or.inl h')
    have hb : HasDerivAt cantorStaircase 0 (3 * x - 2) := by
      by_contra h'
      exact h (Or.inr h')
    exact hx (cantor_deriv_recursive ha hb)
  have h := (measure_mono cover (μ := volume)).trans (measure_union_le _ _)
  unfold T R at h
  rw [volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0),
    volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0), measure_preimage_add_right] at h
  have hp : ENNReal.ofReal |(3 : ℝ)⁻¹| * volume N ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hp,hp⟩) h
  rw [ENNReal.toReal_add hp hp, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at hk
  norm_num at hk
  have hz : (volume N).toReal = 0 := by linarith [ENNReal.toReal_nonneg (a := volume N)]
  exact ae_iff.mpr (((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right hfin)

noncomputable def cantorState : State 1 :=
  (Integrable.toL1 cantorStaircase cantor_continuous.integrableOn_Icc,
    Integrable.toL1 (fun _ => 1) (integrable_const _))

/-- A nonzero charge on an explicit continuous displacement whose derivative
vanishes a.e. and which has no jump anywhere. -/
theorem target_cantor (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) :
    target E G A cantorState = ENNReal.ofReal (strength E G A) := by
  have hi : Integrable cantorStaircase (rod 1) := cantor_continuous.integrableOn_Icc
  have hu : ∀ᵐ t ∂rod 1, cantorState.1 t = cantorStaircase t := hi.coeFn_toL1
  have hv : ∀ᵐ t ∂rod 1, cantorState.2 t = 1 :=
    (integrable_const (μ := rod 1) (1 : ℝ)).coeFn_toL1
  rw [target_staircase one_pos hE hG hA cantor_continuous cantor_monotone
    (ae_restrict_of_ae cantor_deriv_ae) hu hv, cantor_left le_rfl, cantor_right le_rfl,
    sub_zero, mul_one]

theorem cantor_no_jump (x : ℝ) : jumpSize cantorStaircase x = 0 := by
  have h := cantor_continuous.continuousAt (x := x)
  rw [jumpSize, h.continuousWithinAt.leftLim_eq, h.continuousWithinAt.rightLim_eq]
  simp

theorem cantor_not_ac : ¬ AbsolutelyContinuousOnInterval cantorStaircase 0 1 := by
  intro h
  have hz : (∫ t in (0 : ℝ)..1, deriv cantorStaircase t) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [ae_restrict_of_ae cantor_deriv_ae] with x hx using hx.deriv
  rw [h.integral_deriv_eq_sub, cantor_left le_rfl, cantor_right le_rfl] at hz
  norm_num at hz



/-- Dropping the singular continuous term on BV would assign zero here.
This does not evaluate the SBV functional outside its admissible class. -/
theorem cantor_charge_gap (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) :
    let f := strength E G A
    Integrable (fun x => bulk E f (deriv cantorStaircase x)) (rod 1) ∧
    Summable (pointCost G f cantorStaircase) ∧
    (∫ t, bulk E f (deriv cantorStaircase t) ∂rod 1) +
      (∑' x, pointCost G f cantorStaircase x) = 0 ∧
    0 < target E G A cantorState := by
  intro f
  have hf : 0 < f := effective_strength_pos hE hG hA
  have hu : (fun t => bulk E f (deriv cantorStaircase t)) =ᵐ[rod 1] fun _ => 0 := by
    filter_upwards [ae_restrict_of_ae cantor_deriv_ae] with t ht
    rw [ht.deriv, bulk, abs_zero, ite_eq_left (div_pos hf hE).le]
    ring
  have hp : pointCost G f cantorStaircase = fun _ => 0 := by
    ext x
    rw [pointCost, cantor_no_jump, cohesive, ite_eq_left (show 0 ≤ 2 * G / f by positivity)]
    simp
  rw [hp, integral_congr_ae hu, target_cantor hE hG hA]
  exact ⟨(integrable_const _).congr hu.symm, summable_zero, by simp, ENNReal.ofReal_pos.mpr hf⟩

end LeanPF.Gamma
