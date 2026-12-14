module

public import LeanPF.Gamma.Energy

/-! The two fields are genuine L¹ classes. Use the absolutely continuous
representatives, not the arbitrary pointwise representatives of the quotient. -/

@[expose] public section
namespace LeanPF.Gamma
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable abbrev rod (L : ℝ) := volume.restrict (Icc 0 L)
noncomputable abbrev Field (L : ℝ) := Lp ℝ 1 (rod L)
noncomputable abbrev State (L : ℝ) := Field L × Field L
abbrev Pair := (ℝ → ℝ) × (ℝ → ℝ)

variable {L E G b A B : ℝ}

def Represents (p : State L) (w : Pair) : Prop :=
  Admissible 0 L w.1 w.2 ∧ w.1 =ᵐ[rod L] p.1 ∧ w.2 =ᵐ[rod L] p.2

noncomputable def raw (L E G b A : ℝ) (w : Pair) :=
  ∫ t in (0:ℝ)..L, density E G b A w.1 w.2 t

open Classical in
noncomputable def phase (E G b A : ℝ) (p : State L) : ℝ≥0∞ :=
  if h : ∃ w, Represents p w then ENNReal.ofReal (raw L E G b A h.choose) else ∞

theorem rep_unique (hL : 0 < L) {p : State L} {w w' : Pair}
    (h : Represents p w) (k : Represents p w') :
    raw L E G b A w = raw L E G b A w' := by
  have u := Measure.eqOn_Icc_of_ae_eq volume hL.ne (h.2.1.trans k.2.1.symm)
    (by simpa [uIcc_of_le hL.le] using h.1.acU.continuousOn)
    (by simpa [uIcc_of_le hL.le] using k.1.acU.continuousOn)
  have v := Measure.eqOn_Icc_of_ae_eq volume hL.ne (h.2.2.trans k.2.2.symm)
    (by simpa [uIcc_of_le hL.le] using h.1.acV.continuousOn)
    (by simpa [uIcc_of_le hL.le] using k.1.acV.continuousOn)
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_lt hL]
  intro t ht
  have hm : Icc (0:ℝ) L ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hu : w.1 =ᶠ[𝓝 t] w'.1 := mem_of_superset hm (fun _ h => u h)
  have hv : w.2 =ᶠ[𝓝 t] w'.2 := mem_of_superset hm (fun _ h => v h)
  unfold density
  rw [hu.deriv_eq,hv.deriv_eq,v (Ioo_subset_Icc_self ht)]

theorem phase_eval (hL : 0 < L) {p : State L} {w : Pair} (h : Represents p w) :
    phase E G b A p = ENNReal.ofReal (raw L E G b A w) := by
  have hx : ∃ w, Represents p w := ⟨w,h⟩
  rw [phase,dite_eq_left hx,rep_unique hL hx.choose_spec h]

theorem raw_nonneg (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hb : 0 < b) (hA : 0 < A) {w : Pair} (h : Admissible 0 L w.1 w.2) :
    0 ≤ raw L E G b A w := by
  exact intervalIntegral.integral_nonneg hL.le fun x hx =>
    density_nonneg hE hG hb hA (h.range x hx)

theorem get_rep (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hb : 0 < b) (hA : 0 < A) {p : State L} (h : phase E G b A p ≠ ∞) :
    ∃ w, Represents p w ∧ raw L E G b A w = (phase E G b A p).toReal := by
  unfold phase at h
  split at h
  · rename_i k
    exact ⟨k.choose,k.choose_spec,by rw [phase_eval hL k.choose_spec,
      ENNReal.toReal_ofReal (raw_nonneg hL hE hG hb hA k.choose_spec.1)]⟩
  · contradiction

theorem phase_antitone (hL : 0 < L) (hE : 0 < E) (hb : 0 < b)
    (hA : 0 < A) (hle : A ≤ B) (p : State L) :
    phase E G b B p ≤ phase E G b A p := by
  have hB := hA.trans_le hle
  unfold phase
  split
  · rename_i h
    have k := h.choose_spec.1
    apply ENNReal.ofReal_le_ofReal
    apply intervalIntegral.integral_mono_on hL.le (k.integrable hL hb hB E G)
      (k.integrable hL hb hA E G)
    intro x hx
    have r := k.range x hx
    have hs : 0 ≤ 1 - h.choose.2 x ^ 2 := by nlinarith [r.1,r.2]
    unfold density
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _)
        (denominator hb hA r) (by gcongr)) (by positivity)) (sq_nonneg _)) _
  · exact le_rfl

/-- Relative perturbation bound. A is the smaller scaling variable. -/
theorem phase_factor (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hb : 0 < b)
    (hA : 0 < A) (hle : A ≤ B) (p : State L) :
    phase E G b A p ≤ ENNReal.ofReal (B/A) * phase E G b B p := by
  have hB := hA.trans_le hle
  have hp := div_pos hB hA
  unfold phase
  split
  · rename_i h
    have k := h.choose_spec.1
    rw [← ENNReal.ofReal_mul hp.le]
    apply ENNReal.ofReal_le_ofReal
    unfold raw
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hL.le (k.integrable hL hb hA E G)
      ((k.integrable hL hb hB E G).const_mul _)
    intro x hx
    have r := k.range x hx
    let v := h.choose.2 x
    have hs : 0 ≤ 1 - v ^ 2 := by unfold v; nlinarith [r.1,r.2]
    have e : weight b A v ≤ B/A * weight b B v := by
      unfold weight
      rw [← mul_div_assoc, div_le_div_iff₀ (denominator hb hA r) (denominator hb hB r)]
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ b*v^4 by positivity)]
    unfold density
    rw [mul_add (B/A)]
    apply add_le_add
    · rw [← mul_assoc (B/A), mul_left_comm (B/A)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (by positivity)) (sq_nonneg _)
    · apply le_mul_of_one_le_left
      · unfold v at hs; positivity
      · exact (one_le_div hA).2 hle
  · simp [ENNReal.mul_top,ENNReal.ofReal_pos.mpr hp |>.ne']

end LeanPF.Gamma
