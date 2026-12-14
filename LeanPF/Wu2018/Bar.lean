module

public import LeanPF.Wu2018.Scale

/-! # Finite rods: displacement control and a homogeneous Neumann alternative -/

@[expose] public section
namespace LeanPF.Wu
open Real Set MeasureTheory

/-- Strain integrated on a symmetric rod of length 2L under uniform tensile stress. -/
noncomputable def extension (M : Material) (A σ L : ℝ) (d : ℝ → ℝ) :=
  2*σ/M.E * ∫ x in (0 : ℝ)..L, 1 / omega A (d x)

noncomputable def compact (u : ℝ → ℝ) (b T x : ℝ) :=
  if x ≤ b * T then u (x/b) else 0

variable {M : Material} {b A f σ T L : ℝ} {u v : ℝ → ℝ}

/-- Derive the displacement split by integrating the actual reciprocal stiffness. -/
theorem Band.extension_eq (h : Band M b A σ T u v) (fit : b * T ≤ L) :
    extension M A σ L (compact u b T) = 2*L*σ/M.E + opening M b A σ T u := by
  let g (x : ℝ) := 1 / omega A (compact u b T x)
  have hg : EqOn g (fun x => (1 / omega A (u (x/b)) - 1) + 1) (Icc 0 (b * T)) := by
    intro x hx
    simp [g,compact,hx.2]
  have he : EqOn g (fun _ => 1) (Ioc (b * T) L) := by
    intro x hx
    simp [g,compact,not_le.mpr hx.1,(omega_endpoints h.coeff).1]
  have hp := (mul_pos h.scale h.span).le
  have hi := h.excess_integrable.add (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
  have ig : IntervalIntegrable g volume 0 (b * T) := by
    apply hi.congr
    rw [uIoc_of_le hp]
    exact hg.symm.mono Ioc_subset_Icc_self
  have ie : IntervalIntegrable g volume (b * T) L := by
    apply (intervalIntegrable_const (c := (1 : ℝ))).congr
    rw [uIoc_of_le fit]
    exact he.symm
  have aux : (∫ x in b * T..L, g x) = ∫ _ in b * T..L, (1 : ℝ) := by
    rw [intervalIntegral.integral_of_le fit, intervalIntegral.integral_of_le fit]
    exact setIntegral_congr_fun measurableSet_Ioc he
  have eq : (∫ x in (0 : ℝ)..b * T, g x) =
      ∫ x in (0 : ℝ)..b * T, (1 / omega A (u (x/b)) - 1) + 1 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hp]
    exact hg
  change 2*σ/M.E * (∫ x in (0 : ℝ)..L, g x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals ig ie,aux,eq,
    intervalIntegral.integral_add h.excess_integrable intervalIntegrable_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const]
  simp only [opening,smul_eq_mul]
  ring

/-- The affine displacement along the derived open branch. -/
noncomputable def delta (M : Material) (f L m : ℝ) :=
  2*L*(f*(1-m))/M.E + 2*M.G/f*m

theorem Band.total (hf : 0 < f) (h : Band M b (calibrated M f b) σ T u v)
    (fit : b * T ≤ L) :
    extension M (calibrated M f b) σ L (compact u b T) = delta M f L (u 0) := by
  obtain ⟨_,ht,hw,_⟩ := linear_response hf h
  rw [h.extension_eq fit,hw,ht]
  rfl

theorem delta_deriv (M : Material) (f L m : ℝ) :
    HasDerivAt (delta M f L) (2*M.G/f - 2*L*f/M.E) m := by
  have hd := hasDerivAt_id' m
  have h := ((((hd.const_sub 1).const_mul f).const_mul (2*L)).div_const M.E).add
    (hd.const_mul (2*M.G/f))
  apply h.congr_deriv
  ring

/-- Strict increase in opening parameter is compatible with strictly increasing
end displacement exactly below the Irwin threshold (half-length convention). -/
theorem displacement_iff (M : Material) (hf : 0 < f) (L : ℝ) {m n : ℝ} (hm : m < n) :
    delta M f L m < delta M f L n ↔ L < lch M f := by
  have he := M.Epos
  rw [← sub_pos, show delta M f L n - delta M f L m =
      (2*M.G/f - 2*L*f/M.E)*(n-m) by unfold delta; ring,
      mul_pos_iff_of_pos_right (sub_pos.mpr hm), sub_pos]
  unfold lch
  field_simp

/-- The homogeneous Neumann branch solves the same local active equation, with
no intact tip. This is not a solution of the localized free-boundary problem. -/
theorem homogeneous (M : Material) (hb : 0 < b) (hf : 0 < f) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) (L : ℝ) :
    let A := calibrated M f b
    let σ := f*y^2
    σ^2/(2*M.E)*deriv (phi A) (1-y) = M.G/(π*b)*(deriv α (1-y) - 2*0) ∧
    extension M A σ L (fun _ => 1-y) - 2*L*σ/M.E =
      (2*M.G/f)*(2*L/(π*b))*(1-y^2) := by
  have he := M.Epos
  have hg := M.Gpos
  have hy0 := hy.1
  have hd : 1-y ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith⟩
  have eq := compliance (calibrated_pos M hf hb) hd
  dsimp only
  constructor
  · rw [active_iff M hb hd.2,sub_sub_cancel]
    unfold calibrated lch
    field_simp
    ring
  unfold extension
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,sub_eq_iff_eq_add.mp eq]
  unfold phi calibrated lch α
  rw [sub_sub_cancel]
  field_simp
  ring

/-- In the intact exterior, q = d_tt = 0 and the residual has the inactive sign. -/
theorem Band.exterior (h : Band M b A σ T u v) :
    σ^2/(2*M.E)*deriv (phi A) 0 < M.G/(π*b)*deriv α 0 := by
  have he := M.Epos
  have hg := M.Gpos
  have hb := h.scale
  have ha := h.coeff
  have hp := strength_pos M hb ha
  have hl : σ < strength M b A := by
    exact h.traction.trans_lt (mul_lt_of_lt_one_right hp h.height.2)
  have hs : σ^2 < strength M b A ^ 2 := by
    nlinarith [h.tension]
  rw [strength_sq M hb ha] at hs
  rw [(phi_hasDerivAt A zero_lt_one).deriv, (alpha_hasDerivAt 0).deriv]
  norm_num
  field_simp at hs ⊢
  linarith only [hs]

/-- Equality at the critical rod length gives a displacement plateau. -/
theorem plateau (M : Material) {f : ℝ} (hf : 0 < f) (m : ℝ) :
    delta M f (lch M f) m = 2*M.G/f := by
  have he := M.Epos
  unfold delta lch
  field_simp
  ring

end LeanPF.Wu
