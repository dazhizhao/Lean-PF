module

public import LeanPF.PlaneStress.Strip

/-!
# Associated driving force under transverse constraint

The strip stress and the measured excess displacement always use the original
plane-stress tensor. Only the scalar reduction uses the effective modulus.
-/

@[expose] public section
namespace LeanPF.PlaneStress

open Real Set LeanPF.Wu MeasureTheory

variable {ν A b L H T z f : ℝ}

noncomputable def constrainedMaterial (M : Material) (hν : Valid ν) : Material :=
  ⟨M.E / q ν, M.G, div_pos M.Epos (q_pos hν), M.Gpos⟩

noncomputable def associatedDriving (M : Material) (ν b A L z T x y : ℝ) :=
  associated M ν A (D b z x) (strain (U M ν b A L z T) 0 x y)

/-- Reduction of the energy-derived force evaluated on the two-dimensional field. -/
theorem variational_drive (M : Material) (b L : ℝ) (hν : Valid ν) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hT : 0 ≤ T) (x y : ℝ) :
    associatedDriving M ν b A L z T x y =
      T ^ 2 / (2 * (constrainedMaterial M hν).E) * deriv (phi A) (D b z x) := by
  rw [associatedDriving,strip_strain M ν b L T hA hz,
    (variational_rankine_comparison M hν hA (D_range b hz x) hT).1,
    constrained_rankine_reduction M hν hA (D_range b hz x) hT]
  have he := M.Epos
  have hq := q_pos hν
  simp only [constrainedMaterial]
  field_simp

/-- The same in-plane constraint and lateral reactions apply to the associated
model. The fracture energy in the damage balance is unchanged. -/
theorem variational_embedding (M : Material) (hν : Valid ν) (hb : 0 < b) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hL : b * π / 2 < L) (hH : 0 < H) :
    let N := constrainedMaterial M hν
    let t := strength N b A * z
    Mechanics L H t (ν * t) (actual M ν b A L z t) ∧
      DamageBalance N b L H (D b z) (associatedDriving M ν b A L z t) := by
  intro N t
  exact ⟨equilibrium_2D M b L H t hν hA hz,
    damage_balance N hb hA hz hL hH
      (variational_drive M b L hν hA hz (mul_pos (strength_pos N hb hA) hz.1).le)⟩

/-- The excess over the intact baseline is computed with the original tensor.
The compliance prefactor cancels the effective modulus in the opening integral. -/
theorem variational_opening (M : Material) (hν : Valid ν) (hb : 0 < b) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hL : b * π / 2 < L) :
    let F := strength (constrainedMaterial M hν) b A
    excess M ν b A L z (F * z) = 2 * M.G / F * (1 - z) := by
  let N := constrainedMaterial M hν
  have hq := q_pos hν
  have he := M.Epos
  have hp : q ν * N.E / M.E = 1 := by
    simp only [N,constrainedMaterial]
    field_simp
  intro F
  rw [opening_transfer M N ν hb hA hz hL,hp,one_mul,
    (profile_is_band N hb hA hz.1 hz.2).jump,profile_center hz.1.le]
  rfl

/-- The measured open branch determines the line whose area is evaluated here.
The integral includes the endpoint limits, without requiring a smooth fully
separated displacement field. -/
theorem variational_response (M : Material) (hν : Valid ν) (hb : 0 < b) (hA : 0 < A)
    (hL : b * π / 2 < L) :
    let F := strength (constrainedMaterial M hν) b A
    (∀ z ∈ Ioo (0 : ℝ) 1,
      F * z = F * (1 - F * excess M ν b A L z (F * z) / (2 * M.G))) ∧
    IntervalIntegrable (fun w => F * (1 - F * w / (2 * M.G))) volume 0 (2 * M.G / F) ∧
    (∫ w in (0 : ℝ)..2 * M.G / F, F * (1 - F * w / (2 * M.G))) = M.G := by
  intro F
  refine ⟨?_,fracture_work (constrainedMaterial M hν) hb hA⟩
  intro z hz
  have hf : 0 < F := strength_pos _ hb hA
  have hg := M.Gpos
  have hw : excess M ν b A L z (F * z) = 2 * M.G / F * (1 - z) :=
    variational_opening M hν hb hA hz hL
  rw [hw]
  field_simp
  ring

/-- Retaining the Rankine calibration increases the associated strength
for every strictly positive Poisson ratio. -/
theorem variational_original_scale (M : Material) (hν : Valid ν) (hb : 0 < b)
    (hf : 0 < f) :
    let F := strength (constrainedMaterial M hν) b (calibrated M f b)
    F ^ 2 = f ^ 2 / q ν ∧ (0 < ν → f < F) := by
  intro F
  have ha := calibrated_pos M hf hb
  have hq := q_pos hν
  have he : F ^ 2 = f ^ 2 / q ν := by
    have h := strength_sq M hb ha
    rw [strength_calibrated M hf hb] at h
    unfold F
    rw [strength_sq _ hb ha]
    simp only [constrainedMaterial]
    rw [h]
    ring
  refine ⟨he,?_⟩
  intro hn
  have hp : 0 < F := strength_pos _ hb ha
  have hlt : f ^ 2 < F ^ 2 := by
    rw [he,lt_div_iff₀ hq]
    exact mul_lt_of_lt_one_right (sq_pos_of_pos hf) (sub_lt_self _ (sq_pos_of_pos hn))
  nlinarith

/-- Recalibration with the effective modulus recovers the prescribed peak,
measured opening and total traction work. -/
theorem variational_recalibration (M : Material) (hν : Valid ν) (hb : 0 < b)
    (hf : 0 < f) (hL : b * π / 2 < L) :
    let N := constrainedMaterial M hν
    let A := calibrated N f b
    A = calibrated M f b / q ν ∧ strength N b A = f ∧
    (∀ z ∈ Ioo (0 : ℝ) 1, excess M ν b A L z (f * z) = 2 * M.G / f * (1 - z)) ∧
    (∀ z ∈ Ioo (0 : ℝ) 1, f * z = f * (1 - f * excess M ν b A L z (f * z) / (2 * M.G))) ∧
    IntervalIntegrable (fun w => f * (1 - f * w / (2 * M.G))) volume 0 (2 * M.G / f) ∧
    (∫ w in (0 : ℝ)..2 * M.G / f, f * (1 - f * w / (2 * M.G))) = M.G := by
  intro N A
  have hA : 0 < A := calibrated_pos N hf hb
  have he : strength N b A = f := strength_calibrated N hf hb
  refine ⟨?_,he,?_,?_⟩
  · simp only [A,N,calibrated,lch,constrainedMaterial]
    ring
  · intro z hz
    have h := variational_opening M hν hb hA hz hL
    dsimp only at h
    rwa [he] at h
  · have h := variational_response M hν hb hA hL
    dsimp only at h
    rwa [he] at h

end LeanPF.PlaneStress
