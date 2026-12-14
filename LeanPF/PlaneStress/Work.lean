module

public import LeanPF.PlaneStress.Equivalence

/-! Work per unit fracture area. The path is parametrized by the decreasing
integrity z. Oriented external work therefore includes any snap-back. -/

@[expose] public section
namespace LeanPF.PlaneStress
open LeanPF.Wu Real Set MeasureTheory

noncomputable def stored (M : Material) (ν b A L z T : ℝ) :=
  ∫ x in -L..L, omega A (D b z x) * elastic M ν (strain (U M ν b A L z T) 0 x 0)

noncomputable def extensionPath (M : Material) (ν F L z : ℝ) :=
  q ν * (2*L*(F*z)/M.E + 2*M.G/F*(1-z))

/-- First load elastically to the peak, then integrate T dΔ. -/
noncomputable def externalWork (M : Material) (ν F L z : ℝ) :=
  F * extensionPath M ν F L 1 / 2 +
  ∫ r in (1 : ℝ)..z, F*r * deriv (extensionPath M ν F L) r

variable {ν b A L z : ℝ}

theorem end_displacement (M : Material) (ν : ℝ) (hb : 0 < b) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hL : b * π / 2 < L) :
    U M ν b A L z (strength M b A*z) L 0 = extensionPath M ν (strength M b A) L z := by
  have h := constrained_opening M ν hb hA hz hL
  rw [excess,show U M ν b A L z (strength M b A*z) (-L) 0 = 0 by simp [U],
    intervalIntegral.integral_const,smul_eq_mul,axial,(omega_endpoints hA).1] at h
  unfold extensionPath
  rw [sub_zero, sub_eq_iff_eq_add] at h
  rw [h]
  ring

theorem stored_eq (M : Material) (b L T : ℝ) (hν : Valid ν) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    stored M ν b A L z T = T/2 * U M ν b A L z T L 0 := by
  unfold stored U
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  have hd := D_range b hz x
  have hw := intact_stiffness hA hd
  change omega A (D b z x) * elastic M ν (strain (U M ν b A L z T) 0 x 0) = _
  rw [strip_strain M ν b L T hA hz]
  simp only [elastic,(constraint_stress M hν hA hd T).1,mul_zero,add_zero]
  field_simp

theorem path_rate (M : Material) (ν F L r : ℝ) :
    HasDerivAt (extensionPath M ν F L) (q ν * (2*L*F/M.E - 2*M.G/F)) r := by
  have h := hasDerivAt_id' r
  apply (((((h.const_mul F).const_mul (2*L)).div_const M.E).add
    ((h.const_sub 1).const_mul (2*M.G/F))).const_mul (q ν)).congr_deriv
  ring

/-- The stored elastic increment is removed from external work. The remaining
mechanical dissipation equals q times the explicitly integrated surface term. -/
theorem work_minus_storage (M : Material) (hν : Valid ν) (hb : 0 < b) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hL : b * π / 2 < L) :
    let F := strength M b A
    externalWork M ν F L z - stored M ν b A L z (F*z) =
      q ν * (M.G * (2/π * ∫ t in (0 : ℝ)..π/2, α (profile z t) + deriv (profile z) t ^ 2)) := by
  intro F
  have hf : 0 < F := strength_pos M hb hA
  have he := M.Epos
  have hd : U M ν b A L z (F*z) L 0 = extensionPath M ν F L z :=
    end_displacement M ν hb hA hz hL
  rw [stored_eq M b L _ hν hA hz,hd,surface_integral hz.1.le hz.2.le]
  simp only [externalWork,(path_rate M ν F L _).deriv,extensionPath]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_id]
  field_simp
  ring

/-- Accumulated cohesive work includes recoverable opening energy. -/
theorem partial_work (M : Material) (hν : Valid ν) {F : ℝ} (hf : 0 < F)
    (hz : z ∈ Icc (0 : ℝ) 1) :
    let w := 2*(q ν*M.G)/F*(1-z)
    (∫ s in (0 : ℝ)..w, F*(1-F*s/(2*(q ν*M.G)))) =
      q ν*M.G*(1-z) + F*z*w/2 := by
  intro w
  have h := surface_work_split hf (mul_pos (q_pos hν) M.Gpos) hz.1 hz.2
  rw [surface_integral hz.1 hz.2] at h
  exact h

theorem poisson_loss (hν : Valid ν) {X : ℝ} (hX : 0 < X) :
    (X-q ν*X)/X = ν^2 ∧ 0 ≤ ν^2 ∧ ν^2 < 1/4 ∧ 3/4 < q ν ∧ q ν ≤ 1 := by
  unfold q
  refine ⟨by field_simp; ring, sq_nonneg _, ?_, ?_, ?_⟩ <;> nlinarith [hν.1,hν.2]

theorem poisson_decrease {μ : ℝ} (hν : Valid ν) (h : ν < μ) {X : ℝ} (hX : 0 < X) :
    q μ * X < q ν * X := by
  apply mul_lt_mul_of_pos_right _ hX
  unfold q
  nlinarith [hν.1]

end LeanPF.PlaneStress
