module

public import LeanPF.PlaneStress.Constitutive
public import LeanPF.PlaneStress.Profile

/-! A rectangular strip centred at zero with physical half-length L and half-height H.
The trial axial displacement is a primitive of the strain from the inverse constitutive law.
No traction-separation law enters the construction. -/

@[expose] public section
namespace LeanPF.PlaneStress
open Real Set LeanPF.Wu MeasureTheory

noncomputable def U (M : Material) (ν b A L z T : ℝ) : Field2 :=
  fun x _ => ∫ t in -L..x, axial M ν A T (D b z t)

noncomputable def actual (M : Material) (ν b A L z T x y : ℝ) :=
  stress M ν A (D b z x) (strain (U M ν b A L z T) 0 x y)

noncomputable def driving (M : Material) (ν b A L z T x y : ℝ) :=
  rankine M ν A (D b z x) (strain (U M ν b A L z T) 0 x y)

/-- Difference of measured and intact displacements under the same nominal traction. -/
noncomputable def excess (M : Material) (ν b A L z T : ℝ) :=
  U M ν b A L z T L 0 - U M ν b A L z T (-L) 0 -
    (∫ _ in -L..L, axial M ν A T 0)

variable {b A ν z H L T : ℝ}

theorem axial_continuous (M : Material) (ν b T : ℝ) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    Continuous (fun t => axial M ν A T (D b z t)) := by
  have hw : Continuous (fun t => omega A (D b z t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have h := D_range b hz t
    exact (omega_deriv hA ⟨h.1,h.2.le⟩).continuousAt.comp
      (D_regular b hz).continuous.continuousAt
  exact continuous_const.mul (continuous_const.div hw
    fun t => (intact_stiffness hA (D_range b hz t)).ne')

theorem axial_derivative (M : Material) (ν b L T : ℝ) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) (x y : ℝ) :
    HasDerivAt (fun t => U M ν b A L z T t y) (axial M ν A T (D b z x)) x := by
  have he := axial_continuous M ν b T hA hz
  exact intervalIntegral.integral_hasDerivAt_right (he.intervalIntegrable _ _)
    he.aestronglyMeasurable.stronglyMeasurableAtFilter he.continuousAt

theorem strip_strain (M : Material) (ν b L T : ℝ) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) (x y : ℝ) :
    strain (U M ν b A L z T) 0 x y = ⟨axial M ν A T (D b z x), 0, 0⟩ := by
  rw [strain, (axial_derivative M ν b L T hA hz x y).deriv]
  simp only [Pi.zero_apply, deriv_zero, deriv_const', add_zero, Sym2.mk.injEq, div_eq_zero_iff,
    OfNat.ofNat_ne_zero, or_false, true_and]
  exact (hasDerivAt_const y (U M ν b A L z T x 0)).deriv

theorem strip_stress (M : Material) (b L T : ℝ) (hν : Valid ν)
    (hA : 0 < A) (hz : z ∈ Ioo (0 : ℝ) 1) (x y : ℝ) :
    actual M ν b A L z T x y = ⟨T, ν*T, 0⟩ := by
  rw [actual,strip_strain M ν b L T hA hz]
  exact (constraint_stress M hν hA (D_range b hz x) T).2

theorem strip_drive (M : Material) (b L : ℝ) (hν : Valid ν)
    (hA : 0 < A) (hz : z ∈ Ioo (0 : ℝ) 1) (hT : 0 ≤ T) (x y : ℝ) :
    driving M ν b A L z T x y = T^2/(2*M.E) * deriv (phi A) (D b z x) := by
  rw [driving,strip_strain M ν b L T hA hz]
  exact constrained_rankine_reduction M hν hA (D_range b hz x) hT

/-- Directional contributions to ∫ σ : sym ∇(f,g), integrated along each
corresponding direction first. For smooth tests and continuous stress, Fubini
identifies this with the usual double integral. -/
noncomputable def virtualWork (L H : ℝ) (S : ℝ → ℝ → Sym2) (f g : Field2) :=
  (∫ y in -H..H, ∫ x in -L..L,
    (S x y).xx * deriv (fun t => f t y) x + (S x y).xy * deriv (fun t => g t y) x) +
  (∫ x in -L..L, ∫ y in -H..H,
    (S x y).xy * deriv (f x) y + (S x y).yy * deriv (g x) y)

/-- An essential displacement test on the ends. There is no lateral restriction
when the transverse stress is zero. -/
structure Mechanics (L H T R : ℝ) (S : ℝ → ℝ → Sym2) : Prop where
  traction : ∀ x y, S x y = ⟨T, R, 0⟩
  divX : ∀ x y, HasDerivAt (fun t => (S t y).xx) 0 x ∧ HasDerivAt (fun t => (S x t).xy) 0 y
  divY : ∀ x y, HasDerivAt (fun t => (S t y).xy) 0 x ∧ HasDerivAt (fun t => (S x t).yy) 0 y
  weak : ∀ f g, DamageTest f → DamageTest g →
    (∀ y, f (-L) y = 0 ∧ f L y = 0) → (R = 0 ∨ ∀ x, g x (-H) = 0 ∧ g x H = 0) →
    virtualWork L H S f g = 0

theorem equilibrium_2D (M : Material) (b L H T : ℝ) (hν : Valid ν)
    (hA : 0 < A) (hz : z ∈ Ioo (0 : ℝ) 1) :
    Mechanics L H T (ν*T) (actual M ν b A L z T) := by
  have hs := strip_stress M b L T hν hA hz
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro x y
    simp only [hs]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  · intro x y
    simp only [hs]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  intro f g hf hg hx hy
  have X (y : ℝ) : (∫ x in -L..L, deriv (fun t => f t y) x) = 0 := by
    have hc : Continuous (deriv (fun t => f t y)) :=
      hf.dx.comp (show Continuous (fun x : ℝ => (x,y)) by fun_prop)
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.diffX y x)
      (hc.intervalIntegrable _ _), (hx y).1, (hx y).2, sub_zero]
  have Y (x : ℝ) : ν*T * (∫ y in -H..H, deriv (g x) y) = 0 := by
    rcases hy with h|h
    · rw [h,zero_mul]
    have hc : Continuous (deriv (g x)) :=
      hg.dy.comp (show Continuous (fun y : ℝ => (x,y)) by fun_prop)
    rw [intervalIntegral.integral_deriv_eq_sub (fun y _ => hg.diffY x y)
      (hc.intervalIntegrable _ _), (h x).1, (h x).2, sub_zero, mul_zero]
  simp only [virtualWork, hs, zero_mul, add_zero, zero_add,
    intervalIntegral.integral_const_mul, X, mul_zero, Y]
  simp


/-- N carries the modulus in the damage equation. M is the actual material
in the plane-stress stress-strain law. The integral uses both halves. -/
theorem opening_transfer (M N : Material) (ν : ℝ) (hb : 0 < b) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hL : b * π / 2 < L) :
    let t := strength N b A * z
    excess M ν b A L z t = q ν * N.E / M.E * opening N b A t (π/2) (profile z) := by
  intro t
  have he := M.Epos
  have hn := N.Epos
  have fit : b * (π/2) ≤ L := by linarith only [hL]
  have hl : 0 < L := (mul_pos hb pi_div_two_pos).trans_le fit
  let f := fun x => axial M ν A t (D b z x)
  have hf : Continuous f := axial_continuous M ν b t hA hz
  have even : (∫ x in -L..0, f x) = ∫ x in (0 : ℝ)..L, f x := by
    have h := intervalIntegral.integral_comp_neg f (a := 0) (b := L)
    rw [neg_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [f,D,bandProfile,neg_div,abs_neg,profile_even]
  have eq : (∫ x in (0 : ℝ)..L, f x) =
      q ν*t/M.E * ∫ x in (0 : ℝ)..L, 1 / omega A (compact (profile z) b (π/2) x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl.le]
    intro x hx
    have hd : D b z x = compact (profile z) b (π/2) x := by
      simp only [D,bandProfile,compact,abs_of_nonneg (div_nonneg hx.1 hb.le),div_le_iff₀ hb,
        mul_comm (π/2)]
    simp only [f,axial,hd]
  have h := (profile_is_band N hb hA hz.1 hz.2).extension_eq fit
  change extension N A t L (compact (profile z) b (π/2)) =
    2*L*t/N.E + opening N b A t (π/2) (profile z) at h
  unfold extension at h
  change (∫ x in -L..L, f x) - (∫ x in -L..-L, f x) - (∫ _ in -L..L, axial M ν A t 0) = _
  rw [intervalIntegral.integral_same, sub_zero,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-L) 0)
      (hf.intervalIntegrable 0 L), even, eq, intervalIntegral.integral_const,
      smul_eq_mul, axial, (omega_endpoints hA).1, div_one, mul_one]
  rw [show opening N b A t (π/2) (profile z) = _ from eq_sub_of_add_eq' h.symm]
  field_simp
  ring

theorem constrained_opening (M : Material) (ν : ℝ) (hb : 0 < b) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hL : b * π / 2 < L) :
    excess M ν b A L z (strength M b A*z) = q ν * (2*M.G / strength M b A * (1-z)) := by
  have he := M.Epos
  rw [opening_transfer M M ν hb hA hz hL,(profile_is_band M hb hA hz.1 hz.2).jump,
    profile_center hz.1.le, mul_div_cancel_right₀ _ he.ne']

theorem constrained_profile (M : Material) (hν : Valid ν) (hb : 0 < b) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hL : b * π / 2 < L) (hH : 0 < H) :
    DamageBalance M b L H (D b z) (driving M ν b A L z (strength M b A * z)) :=
  damage_balance M hb hA hz hL hH
    (strip_drive M b L hν hA hz (mul_pos (strength_pos M hb hA) hz.1).le)

/-- The actual boundary values, equilibrium and damage inequalities for the
prescribed displacement corresponding to this member of the branch. -/
def StripSolution (M : Material) (ν b A L H z T R : ℝ) : Prop :=
  (∀ y, U M ν b A L z T (-L) y = 0 ∧ U M ν b A L z T L y = U M ν b A L z T L 0) ∧
  D b z (-L) = 0 ∧ D b z L = 0 ∧
  Mechanics L H T R (actual M ν b A L z T) ∧
  DamageBalance M b L H (D b z) (driving M ν b A L z T)

theorem constrained_embedding (M : Material) (hν : Valid ν) (hb : 0 < b) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hL : b * π / 2 < L) (hH : 0 < H) :
    StripSolution M ν b A L H z (strength M b A * z) (ν*(strength M b A * z)) := by
  have he : b * π / 2 ≤ |L| := hL.le.trans (le_abs_self L)
  refine ⟨fun y => ⟨?_,rfl⟩,(D_intact hb hz (x := -L) (by rwa [abs_neg])).1,
    (D_intact hb hz he).1, equilibrium_2D M b L H _ hν hA hz,
    constrained_profile M hν hb hA hz hL hH⟩
  simp [U]

theorem zero_poisson_embedding (M : Material) (hb : 0 < b) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hL : b * π / 2 < L) (hH : 0 < H) :
    StripSolution M 0 b A L H z (strength M b A * z) 0 := by
  simpa only [zero_mul] using constrained_embedding M (ν := 0)
    ⟨le_rfl, by norm_num⟩ hb hA hz hL hH

end LeanPF.PlaneStress
