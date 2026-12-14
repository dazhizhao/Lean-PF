module

public import LeanPF.Wu2018.Bar

/-!
# Fixed displacement on the exact family of partial profiles

For a comparison at fixed end displacement the uniform tensile stress must be
re-equilibrated for each competitor. Only the initial profile is required to solve
the active phase-field equation at that displacement. The trial family is
one-dimensional, so a lower energy disproves minimality while a higher energy
does not imply full stability.
-/

@[expose] public section

namespace LeanPF.Wu
open Real Set MeasureTheory
open scoped Topology

/-- The compliance is computed from the compact profile by applying a unit stress. -/
noncomputable def rodCompliance (M : Material) (f b L z : ℝ) :=
  extension M (calibrated M f b) 1 L (compact (profile z) b (π / 2))

/-- Total energy for displacement `Δ` after equilibrating axial strain.
The first term is the surface integral over both halves of the band. -/
noncomputable def trialEnergy (M : Material) (f b L Δ z : ℝ) :=
  M.G * (2 / π * (∫ t in (0 : ℝ)..π / 2,
    α (profile z t) + deriv (profile z) t ^ 2)) +
    Δ^2 / (2 * rodCompliance M f b L z)

variable {b L f z y : ℝ}

/-- All competitors with smaller residual integrity increase damage pointwise. -/
theorem compact_order (hb : 0 < b) (hy : 0 < y) (hyz : y ≤ z) {x : ℝ} (hx : 0 ≤ x) :
    compact (profile z) b (π / 2) x ≤ compact (profile y) b (π / 2) x := by
  unfold compact
  split
  · rename_i h
    have hi : |x/b| ≤ π / 2 := by
      rw [abs_of_nonneg (div_nonneg hx hb.le), div_le_iff₀ hb, mul_comm]
      exact h
    simpa only [bandProfile, hi, ite_true] using bandProfile_order hy.le hyz (x/b)
  · exact le_rfl

/-- A positive dimensionless compliance factor, including at the critical rod length. -/
theorem rod_factor_pos (M : Material) (hf : 0 < f) (hL : 0 < L)
    (hz : z ∈ Ioo (0 : ℝ) 1) : 0 < 1 + (L / lch M f - 1) * z := by
  have hch : 0 < lch M f := div_pos (mul_pos M.Epos M.Gpos) (sq_pos_of_pos hf)
  linarith [mul_pos (div_pos hL hch) hz.1, hz.2]

theorem rod_delta (M : Material) (hf : 0 < f) (L z : ℝ) :
    delta M f L (1-z) = (2*M.G/f) * (1 + (L/lch M f - 1) * z) := by
  have := M.Gpos
  have := M.Epos
  unfold delta lch
  field_simp
  ring

/-- Evaluate the physical compliance via the band solution and its extension split. -/
theorem rod_compliance (M : Material) (hf : 0 < f) (hb : 0 < b) (fit : b * (π / 2) ≤ L)
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    rodCompliance M f b L z = 2*M.G/f^2 * (1 + (L/lch M f - 1)*z) / z := by
  have h := profile_is_band M hb (calibrated_pos M hf hb) hz.1 hz.2
  rw [strength_calibrated M hf hb] at h
  have he := h.total hf fit
  rw [profile_center hz.1.le, rod_delta M hf L z] at he
  have eq : (f*z) * rodCompliance M f b L z = (2*M.G/f) * (1 + (L/lch M f - 1)*z) := by
    rw [← he]
    unfold rodCompliance extension
    ring
  have := hz.1
  apply mul_left_cancel₀ (mul_pos hf hz.1).ne'
  rw [eq]
  field_simp

theorem rod_compliance_pos (M : Material) (hf : 0 < f) (hb : 0 < b)
    (fit : b * (π / 2) ≤ L) (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 < rodCompliance M f b L z := by
  have hp := rod_factor_pos M hf ((mul_pos hb pi_div_two_pos).trans_le fit) hz
  have := hz.1
  have := M.Gpos
  rw [rod_compliance M hf hb fit hz]
  positivity

/-- Finite compliance and compatibility at the re-equilibrated stress. -/
theorem rod_compatibility (M : Material) (hf : 0 < f) (hb : 0 < b)
    (fit : b * (π / 2) ≤ L) (hz : z ∈ Ioo (0 : ℝ) 1) (Δ : ℝ) :
    IntervalIntegrable (fun x =>
      1 / omega (calibrated M f b) (compact (profile z) b (π / 2) x)) volume 0 L ∧
    extension M (calibrated M f b) (Δ / rodCompliance M f b L z) L
      (compact (profile z) b (π / 2)) = Δ := by
  have hp := rod_compliance_pos M hf hb fit hz
  constructor
  · exact intervalIntegral.intervalIntegrable_of_integral_ne_zero fun h => by
      unfold rodCompliance extension at hp
      rw [h, mul_zero] at hp
      exact (lt_irrefl _) hp
  · calc
      _ = Δ / rodCompliance M f b L z * rodCompliance M f b L z := by
        unfold rodCompliance extension
        ring
      _ = Δ := div_mul_cancel₀ _ hp.ne'

/-- Recoverable energy for the compatible stress on the two symmetric half-rods,
computed directly from the local stress-compliance density. -/
theorem rod_elastic_energy (M : Material) (hf : 0 < f) (hb : 0 < b)
    (fit : b * (π / 2) ≤ L) (hz : z ∈ Ioo (0 : ℝ) 1) (Δ : ℝ) :
    let σ := Δ / rodCompliance M f b L z
    let g := fun x => 1 / omega (calibrated M f b) (compact (profile z) b (π / 2) x)
    IntervalIntegrable (fun x => σ^2 / (2*M.E) * g x) volume 0 L ∧
    2 * (∫ x in (0 : ℝ)..L, σ^2 / (2*M.E) * g x) = Δ^2 / (2 * rodCompliance M f b L z) := by
  intro σ g
  obtain ⟨hi,he⟩ := rod_compatibility M hf hb fit hz Δ
  refine ⟨hi.const_mul _, ?_⟩
  change 2*σ/M.E * (∫ x in (0 : ℝ)..L, g x) = Δ at he
  rw [intervalIntegral.integral_const_mul]
  calc
    _ = σ / 2 * (2*σ/M.E * (∫ x in (0 : ℝ)..L, g x)) := by ring
    _ = _ := by rw [he]; unfold σ; ring

/-- Finite change of elastic plus surface energy at the *same* displacement.
The rod must be long enough to contain a complete band. -/
theorem displacement_gap (M : Material) (hf : 0 < f) (hb : 0 < b)
    (fit : b * (π / 2) ≤ L) (hz : z ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    trialEnergy M f b L (delta M f L (1-z)) y -
    trialEnergy M f b L (delta M f L (1-z)) z =
      M.G * (z-y)^2 * (1 - L/lch M f) / (1 + (L/lch M f - 1)*y) := by
  have hp := (mul_pos hb pi_div_two_pos).trans_le fit
  have hz' := rod_factor_pos M hf hp hz
  have hy' := rod_factor_pos M hf hp hy
  have := hz.1
  have := hy.1
  have := M.Gpos
  unfold trialEnergy
  rw [surface_integral hz.1.le hz.2.le, surface_integral hy.1.le hy.2.le, rod_delta M hf L z,
    rod_compliance M hf hb fit hz, rod_compliance M hf hb fit hy]
  generalize L / lch M f = a at hz' hy' ⊢
  generalize h₁ : 1 + (a - 1) * y = Y at hy' ⊢
  generalize h₂ : 1 + (a - 1) * z = Z at hz' ⊢
  field_simp
  subst Y Z
  ring

/-- The critical length is exactly where the direction of strict comparison changes. -/
theorem displacement_strict (M : Material) (hf : 0 < f) (hb : 0 < b)
    (fit : b * (π / 2) ≤ L) (hz : z ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) z) :
    trialEnergy M f b L (delta M f L (1-z)) z <
    trialEnergy M f b L (delta M f L (1-z)) y ↔ L < lch M f := by
  have hi : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hz.2⟩
  have hd := rod_factor_pos M hf ((mul_pos hb pi_div_two_pos).trans_le fit) hi
  have hn := mul_pos M.Gpos (sq_pos_of_pos (sub_pos.mpr hy.2))
  have hch : 0 < lch M f := div_pos (mul_pos M.Epos M.Gpos) (sq_pos_of_pos hf)
  rw [← sub_pos, displacement_gap M hf hb fit hz hi, div_pos_iff_of_pos_right hd,
    mul_pos_iff_of_pos_left hn, sub_pos, div_lt_one hch]

/-- On a long bar every increment in this comparison family strictly lowers the energy. -/
theorem displacement_descent (M : Material) (hf : 0 < f) (hb : 0 < b)
    (fit : b * (π / 2) ≤ L) (hz : z ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) z) :
    trialEnergy M f b L (delta M f L (1-z)) y <
    trialEnergy M f b L (delta M f L (1-z)) z ↔ lch M f < L := by
  have hi : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hz.2⟩
  have hd := rod_factor_pos M hf ((mul_pos hb pi_div_two_pos).trans_le fit) hi
  have hn := mul_pos M.Gpos (sq_pos_of_pos (sub_pos.mpr hy.2))
  have hch : 0 < lch M f := div_pos (mul_pos M.Epos M.Gpos) (sq_pos_of_pos hf)
  rw [← not_le, ← sub_nonneg, displacement_gap M hf hb fit hz hi, le_div_iff₀ hd,
    zero_mul, mul_nonneg_iff_of_pos_left hn, sub_nonneg, div_le_one hch, not_le]

/-- At critical length the energy is constant throughout the partial profile family. -/
theorem displacement_flat (M : Material) (hf : 0 < f) (hb : 0 < b)
    (fit : b * (π / 2) ≤ lch M f) (hz : z ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    trialEnergy M f b (lch M f) (2*M.G/f) y = trialEnergy M f b (lch M f) (2*M.G/f) z := by
  have hch : 0 < lch M f := div_pos (mul_pos M.Epos M.Gpos) (sq_pos_of_pos hf)
  have he := displacement_gap M hf hb fit hz hy
  rw [plateau M hf, div_self hch.ne', sub_self, mul_zero, zero_div] at he
  exact sub_eq_zero.mp he

/-- The unilateral local-minimum criterion *restricted* to this profile family.
The implication to the left is not a stability claim over arbitrary damage fields. -/
theorem displacement_family_min_iff (M : Material) (hf : 0 < f) (hb : 0 < b)
    (fit : b * (π / 2) ≤ L) (hz : z ∈ Ioo (0 : ℝ) 1) :
    IsLocalMinOn (trialEnergy M f b L (delta M f L (1-z))) (Ioc 0 z) z ↔ L ≤ lch M f := by
  constructor
  · intro h
    have hi : ∀ᶠ y : ℝ in 𝓝[<] z, y ∈ Ioo 0 z := Ioo_mem_nhdsLT hz.1
    have hle : ∀ᶠ y : ℝ in 𝓝[<] z, trialEnergy M f b L (delta M f L (1-z)) z ≤
        trialEnergy M f b L (delta M f L (1-z)) y :=
      Filter.Eventually.filter_mono
        (nhdsWithin_le_of_mem (Filter.mem_of_superset hi Ioo_subset_Ioc_self)) h
    obtain ⟨y, hy, he⟩ := (hi.and hle).exists
    exact le_of_not_gt fun hL => ((displacement_descent M hf hb fit hz hy).mpr hL).not_ge he
  · intro hL
    apply IsMinOn.isLocalMinOn
    intro y hy
    rcases hy.2.eq_or_lt with rfl|hy'
    · exact le_rfl
    · exact le_of_not_gt fun hlt =>
        (not_lt.mpr hL) ((displacement_descent M hf hb fit hz ⟨hy.1,hy'⟩).mp hlt)

end LeanPF.Wu
