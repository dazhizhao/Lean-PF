module

public import LeanPF.Gamma.Probe
public import LeanPF.Gamma.ScaleSpace

/-! # Optimal multiplicative comparison on the entire L¹ state space -/

@[expose] public section
namespace LeanPF.Gamma
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

variable {L E G A B a d : ℝ}

theorem effective_strength_pos (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) :
    0 < strength E G A := by unfold strength; positivity

theorem effective_strength_anti (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) (hAB : A ≤ B) :
    strength E G B ≤ strength E G A := by
  unfold strength
  exact sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (mul_le_mul_of_nonneg_left hAB pi_pos.le))

theorem surface_scale {s c : ℝ} (hs : 0 ≤ s) (hc : 1 ≤ c) :
    surface (c * s) ≤ c * surface s := by
  rcases le_total 1 s with h | h
  · rw [surface_saturated h, mul_one]
    exact (surface_le_one _).trans hc
  rw [surface_quadratic h]
  have hp : 0 ≤ c := zero_le_one.trans hc
  rcases le_total 1 (c * s) with h' | h'
  · apply (surface_le_one _).trans
    exact h'.trans (mul_le_mul_of_nonneg_left (by nlinarith) hp)
  rw [surface_quadratic h']
  linarith only [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ c * s ^ 2 by positivity)]

/-- Physical cell cost as an attained minimum over the physical opening.
The elastic stiffness in this representation is independent of A. -/
theorem fee_opening_isLeast (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (had : a < d) (U V : ℝ) :
    IsLeast ((fun w => E * (|V - U| - w) ^ 2 / (2 * (d - a)) +
      G * surface (strength E G A * w / (2 * G))) '' Icc 0 |V - U|) (fee E G A a d U V) := by
  let l := (d - a) / (π * A)
  let c := strength E G A / (2 * G)
  let s := strength E G A * |V - U| / (2 * G)
  have hl : 0 < l := div_pos (sub_pos.mpr had) (by positivity)
  have hf := effective_strength_pos hE hG hA
  have hc : 0 < c := by unfold c; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have he (w : ℝ) :
      E * (|V - U| - w) ^ 2 / (2 * (d - a)) + G * surface (strength E G A * w / (2 * G)) =
        G * ((s - c * w) ^ 2 / l + surface (c * w)) := by
    rw [mul_add, show strength E G A * w / (2 * G) = c * w by unfold c; ring]
    congr 1
    rw [show s - c * w = c * (|V - U| - w) by unfold s c; ring, mul_pow]
    have hf' : strength E G A ^ 2 = 2 * E * G / (π * A) := sq_sqrt (by positivity)
    have hd := sub_pos.mpr had
    unfold c l
    rw [div_pow, hf']
    field_simp
  constructor
  · obtain ⟨hw,hval⟩ := opening_optimal hl hs
    refine ⟨opening l s / c, ⟨div_nonneg hw.1 hc.le, ?_⟩, ?_⟩
    · apply (div_le_iff₀ hc).mpr
      exact hw.2.trans_eq (by unfold s c; ring)
    · dsimp only
      rw [he, mul_div_cancel₀ _ hc.ne', hval]
      rfl
  · rintro _ ⟨w,hw,rfl⟩
    dsimp only
    rw [he]
    exact mul_le_mul_of_nonneg_left (cost_le_split hl hs (mul_nonneg hc.le hw.1)) hG.le

theorem fee_antitone (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hAB : A ≤ B) (had : a < d) (U V : ℝ) : fee E G B a d U V ≤ fee E G A a d U V := by
  obtain ⟨w,hw,h⟩ := (fee_opening_isLeast hE hG hA had U V).1
  rw [← h]
  refine ((fee_opening_isLeast hE hG (hA.trans_le hAB) had U V).2 ⟨w,hw,rfl⟩).trans ?_
  dsimp only
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (surface_mono
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (effective_strength_anti hE hG hA hAB) hw.1) (by positivity))) hG.le)

theorem fee_distortion (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hAB : A ≤ B) (had : a < d) (U V : ℝ) :
    fee E G A a d U V ≤ strength E G A / strength E G B * fee E G B a d U V := by
  have hB := hA.trans_le hAB
  have hb := effective_strength_pos hE hG hB
  have hc := (one_le_div hb).mpr (effective_strength_anti hE hG hA hAB)
  obtain ⟨w,hw,h⟩ := (fee_opening_isLeast hE hG hB had U V).1
  rw [← h]
  refine ((fee_opening_isLeast hE hG hA had U V).2 ⟨w,hw,rfl⟩).trans ?_
  dsimp only
  rw [mul_add]
  apply add_le_add
  · exact le_mul_of_one_le_left (div_nonneg (by positivity)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr had.le))) hc
  · have hp := hw.1
    rw [mul_left_comm (strength E G A / strength E G B)]
    apply mul_le_mul_of_nonneg_left _ hG.le
    rw [show strength E G A * w / (2 * G) =
      strength E G A / strength E G B * (strength E G B * w / (2 * G)) by field_simp]
    exact surface_scale (by positivity) hc

private theorem target_ratio {c : ℝ} (hc : 0 < c)
    (h : ∀ a d : ℝ, a < d → ∀ U V, fee E G A a d U V ≤ c * fee E G B a d U V)
    (p : State L) : target E G A p ≤ ENNReal.ofReal c * target E G B p := by
  have hc' := (ENNReal.ofReal_pos.mpr hc).ne'
  unfold target
  split
  · unfold partition
    rw [ENNReal.mul_iInf_of_ne hc' ENNReal.ofReal_ne_top]
    apply iInf_mono
    intro S
    unfold variationCost
    rw [ENNReal.mul_iSup]
    apply iSup_mono
    intro P
    rw [← ENNReal.ofReal_mul hc.le]
    apply ENNReal.ofReal_le_ofReal
    unfold Grid.bill
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => h _ _ (P.step i (Finset.mem_range.mp hi)) _ _
  · rw [ENNReal.mul_top hc']

theorem target_antitone (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hAB : A ≤ B) (p : State L) : target E G B p ≤ target E G A p := by
  simpa using target_ratio (E := E) (G := G) (A := B) (B := A)
    one_pos (fun _ _ hd u v => by simpa using fee_antitone hE hG hA hAB hd u v) p

theorem target_distortion (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hAB : A ≤ B) (p : State L) :
    target E G A p ≤ ENNReal.ofReal (strength E G A / strength E G B) * target E G B p :=
  target_ratio (div_pos (effective_strength_pos hE hG hA)
    (effective_strength_pos hE hG (hA.trans_le hAB)))
    (fun _ _ hd => fee_distortion hE hG hA hAB hd) p

theorem family_antitone (hE : 0 < E) (hG : 0 < G) :
    Antitone (fun a : ℝ≥0∞ => family (L := L) E G a) := by
  intro a b hab p
  change family E G b p ≤ family E G a p
  rcases eq_or_lt_of_le hab with he | h
  · rw [he]
  have ha := (h.trans_le le_top).ne
  have hb : b ≠ 0 := (bot_le.trans_lt h).ne'
  by_cases hb' : b = ∞
  · subst b
    by_cases hv : ∀ᵐ x ∂rod L, p.2 x = 1
    · rw [family_top _ _ _ hv]
      exact bot_le
    rw [family, family, ite_eq_left rfl, ite_eq_right hv, ite_eq_right ha]
    split
    · refine le_iSup_of_le (⟨1,one_pos⟩ : {a : ℝ // 0 < a}) ?_
      rw [target, ite_eq_right hv]
    rw [target, ite_eq_right hv]
  have hp := ENNReal.toReal_pos hb hb'
  rw [family, family, ite_eq_right ha, ite_eq_right hb', ite_eq_right hb]
  split
  · exact le_iSup (fun t : {x : ℝ // 0 < x} => target E G t.val p) ⟨b.toReal, hp⟩
  rename_i ha'
  exact target_antitone hE hG (ENNReal.toReal_pos ha' ha) (ENNReal.toReal_mono hb' hab) p



theorem jump_tangent (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) :
    Tendsto (fun r : ℝ => (target E G A (jumpState L r)).toReal / r)
      (𝓝[>] 0) (𝓝 (strength E G A)) := by
  let f := strength E G A
  have hf : 0 < f := effective_strength_pos hE hG hA
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := (tendsto_const_nhds (x := f)).sub (((hi.const_mul (f ^ 2))).div_const (4*G))
  rw [mul_zero, zero_div, sub_zero] at hl
  apply hl.congr'
  filter_upwards [Ioo_mem_nhdsGT (show 0 < 2*G/f by positivity)] with r hr
  have hr' := hr.1
  have hs : 0 ≤ f * r / (2 * G) := by positivity
  rw [target_jump hL hE hG hA hr'.le, ENNReal.toReal_ofReal
    (mul_nonneg hG.le (surface_nonneg hs)), surface_units hG hf, cohesive, ite_eq_left hr.2.le]
  field_simp

/-- The optimal constant is attained as a supremum over shrinking positive jumps.
No finiteness of either functional is imposed on the class of test states. -/
theorem distortion_isLeast (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hA : 0 < A) (hAB : A ≤ B) :
    IsLeast {c : ℝ≥0∞ | ∀ p : State L, target E G A p ≤ c * target E G B p}
      (ENNReal.ofReal (strength E G A / strength E G B)) := by
  refine ⟨target_distortion hE hG hA hAB, ?_⟩
  intro c hc
  by_cases htop : c = ∞
  · rw [htop]; exact le_top
  have hB := hA.trans_le hAB
  rw [ENNReal.ofReal_le_iff_le_toReal htop, div_le_iff₀ (effective_strength_pos hE hG hB)]
  refine le_of_tendsto_of_tendsto (jump_tangent hL hE hG hA)
    ((jump_tangent hL hE hG hB).const_mul c.toReal) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  have hne : target E G B (jumpState L r) ≠ ∞ := by
    rw [target_jump hL hE hG hB hr'.le]
    exact ENNReal.ofReal_ne_top
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top htop hne) (hc (jumpState L r))
  rw [ENNReal.toReal_mul] at h
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hr'.le

/-- The lower comparison has optimal factor one, attained at a saturated jump. -/
theorem saturated_pair (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hA : 0 < A) (hAB : A ≤ B) :
    ∃ r : ℝ, 0 < r ∧ target E G A (jumpState L r) = ENNReal.ofReal G ∧
      target E G B (jumpState L r) = ENNReal.ofReal G := by
  have hB := hA.trans_le hAB
  have hf := effective_strength_pos hE hG hB
  let r := 2 * G / strength E G B
  have hr : 0 < r := by unfold r; positivity
  have hs : strength E G B * r / (2 * G) = 1 := by unfold r; field_simp
  have ht : 1 ≤ strength E G A * r / (2 * G) := hs.symm.le.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (effective_strength_anti hE hG hA hAB) hr.le) (by positivity))
  refine ⟨r,hr,?_⟩
  rw [target_jump hL hE hG hA hr.le, target_jump hL hE hG hB hr.le,
    surface_saturated ht, surface_saturated hs.ge, mul_one]
  exact ⟨rfl,rfl⟩

end LeanPF.Gamma
