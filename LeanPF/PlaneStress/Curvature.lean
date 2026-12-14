module

public import LeanPF.PlaneStress.Profile
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions

/-! # Axial strain on the active band

The fixed-stress derivative is evaluated before the substitution T = F z.
Analytic continuation applies to the interior formula, independently of
the truncation of the physical profile at the two fronts.
-/

@[expose] public section
namespace LeanPF.PlaneStress
open LeanPF.Wu Real Set Filter
open scoped Topology

variable {A b z T ν : ℝ}

/-- The axial strain for nominal uniaxial stress T and damage D. -/
noncomputable def bandStrain (M : Material) (T A b z x : ℝ) :=
  T / (M.E * omega A (D b z x))

private noncomputable def K (b z x : ℝ) := z^2 + (1-z^2) * sin (x/b)^2

private theorem K_pos (b : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) (x : ℝ) : 0 < K b z x :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hz.1)
    (mul_nonneg (by nlinarith [hz.1,hz.2]) (sq_nonneg _))

theorem band_strain_formula (M : Material) (T : ℝ) (hA : 0 < A) (hb : 0 < b)
    (hz : z ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : |x| < b * π / 2) :
    bandStrain M T A b z x = T/M.E * (1-A + A/(z^2 + (1-z^2)*sin (x/b)^2)) := by
  have ht : |x/b| ≤ π/2 := by
    rw [abs_div,abs_of_pos hb,div_le_iff₀ hb]
    linarith
  have hh : (1 - D b z x)^2 = K b z x := by
    rw [D,bandProfile,ite_eq_left ht,profile_sq hz.1.le hz.2.le,K,cos_sq']
    ring
  have hα : α (D b z x) = 1 - K b z x := by unfold α; linarith only [hh]
  have hc := compliance hA (D_range b hz x)
  have hp := K_pos b hz x
  rw [phi,hh,hα,show A*(1-K b z x)/K b z x = A/K b z x - A by field_simp] at hc
  rw [bandStrain,show T / (M.E * omega A (D b z x)) = T/M.E * (1/omega A (D b z x)) by ring]
  congr 1
  change _ = 1-A + A/K b z x
  linarith only [hc]

private noncomputable def Kd (b z x : ℝ) :=
  (1-z^2) * (2*sin (x/b) * (cos (x/b) * (1/b)))

private theorem K_deriv (b z x : ℝ) : HasDerivAt (K b z) (Kd b z x) x := by
  have hi := (hasDerivAt_id' x).div_const b
  apply (((hi.sin.pow 2).const_mul (1-z^2)).const_add (z^2)).congr_deriv
  simp [Kd]

private theorem Kd_zero (b z : ℝ) : HasDerivAt (Kd b z) (2*(1-z^2)/b^2) 0 := by
  have hi := (hasDerivAt_id' (0 : ℝ)).div_const b
  apply (((hi.sin.const_mul 2).mul (hi.cos.mul_const (1/b))).const_mul (1-z^2)).congr_deriv
  simp
  ring

private noncomputable def interiorStrain (M : Material) (T A b z x : ℝ) :=
  T/M.E * (1-A + A/K b z x)

private theorem strain_near_zero (M : Material) (T : ℝ) (hA : 0 < A) (hb : 0 < b)
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    bandStrain M T A b z =ᶠ[𝓝 0] interiorStrain M T A b z := by
  have hp : 0 < b * π / 2 := by positivity
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hp) hp] with x hx
    using band_strain_formula M T hA hb hz (abs_lt.mpr hx)

/-- T is the nominal stress. The material strength does not enter this identity. -/
theorem band_strain_curvature_fixed_stress (M : Material) (T ν : ℝ)
    (hA : 0 < A) (hb : 0 < b) (hz : z ∈ Ioo (0 : ℝ) 1) :
    -ν * deriv (deriv (bandStrain M T A b z)) 0 =
      2*ν*T*A*(1-z^2)/(M.E*b^2*z^4) := by
  have hF : deriv (interiorStrain M T A b z) =
      fun x => T/M.E * ((-A * Kd b z x) / K b z x ^ 2) := by
    funext x
    have hd := ((((hasDerivAt_const x A).fun_div (K_deriv b z x)
      (K_pos b hz x).ne').const_add (1-A)).const_mul (T/M.E)).deriv
    simp only [zero_mul,zero_sub,← neg_mul] at hd
    exact hd
  have h2 := ((((Kd_zero b z).const_mul (-A)).fun_div ((K_deriv b z 0).pow 2)
    (pow_ne_zero 2 (K_pos b hz 0).ne')).const_mul (T/M.E)).deriv
  simp only [Pi.pow_apply] at h2
  rw [(strain_near_zero M T hA hb hz).deriv.deriv_eq,hF,h2]
  simp [Kd,K]
  have hE := M.Epos
  have hZ := hz.1
  field_simp

/-- The factor of z in T = F z cancels one power of z in the denominator. -/
theorem band_strain_curvature_active_branch (M : Material) (F ν : ℝ)
    (hA : 0 < A) (hb : 0 < b) (hz : z ∈ Ioo (0 : ℝ) 1) :
    -ν * deriv (deriv (bandStrain M (F*z) A b z)) 0 =
      2*ν*F*A*(1-z^2)/(M.E*b^2*z^3) := by
  rw [band_strain_curvature_fixed_stress M _ ν hA hb hz]
  have hE := M.Epos
  have hZ := hz.1
  field_simp

/-- This sign test also covers ν = 0 and compressive nominal stresses. -/
theorem band_strain_curvature_positive (M : Material) (T ν : ℝ)
    (hA : 0 < A) (hb : 0 < b) (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 < -ν * deriv (deriv (bandStrain M T A b z)) 0 ↔ 0 < ν*T := by
  have hE := M.Epos
  have hZ := hz.1
  have hp : 0 < 1-z^2 := by nlinarith [hz.2]
  rw [band_strain_curvature_fixed_stress M _ ν hA hb hz,
    div_pos_iff_of_pos_right (by positivity),
    show 2*ν*T*A*(1-z^2) = 2*A*(1-z^2)*(ν*T) by ring,
    mul_pos_iff_of_pos_left (by positivity)]

/-- Every nonempty open subinterval of the band is excluded, including
those at positive distance from the centre. Only the analytic extension of
the interior formula is continued to the centre. -/
theorem band_strain_nonaffine (M : Material) (hT : T ≠ 0) (hA : 0 < A)
    (hb : 0 < b) (hz : z ∈ Ioo (0 : ℝ) 1) {a d : ℝ} (had : a < d)
    (hsub : Ioo a d ⊆ Ioo (-(b * π / 2)) (b * π / 2)) (m c : ℝ) :
    ¬ ∀ x ∈ Ioo a d, bandStrain M T A b z x = m + c*x := by
  intro h
  have hf : AnalyticOnNhd ℝ (interiorStrain M T A b z) univ := by
    intro x _
    have hs : AnalyticAt ℝ (fun t => sin (t/b)) x :=
      Real.analyticAt_sin.comp (analyticAt_id.div analyticAt_const hb.ne')
    have hk : AnalyticAt ℝ (K b z) x :=
      analyticAt_const.add (analyticAt_const.mul (hs.pow 2))
    exact analyticAt_const.mul (analyticAt_const.add
      (analyticAt_const.div hk (K_pos b hz x).ne'))
  have hg : AnalyticOnNhd ℝ (fun t => m+c*t) univ :=
    fun _ _ => analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  obtain ⟨w,hw⟩ := exists_between had
  have heq : interiorStrain M T A b z =ᶠ[𝓝 w] fun t => m+c*t := by
    filter_upwards [Ioo_mem_nhds hw.1 hw.2] with x hx
    exact (band_strain_formula M T hA hb hz (abs_lt.mpr (hsub hx))).symm.trans (h x hx)
  have h0 := strain_near_zero M T hA hb hz
  rw [hf.eq_of_eventuallyEq hg heq] at h0
  have hd : deriv (fun t : ℝ => m+c*t) = fun _ => c :=
    funext fun _ => ((hasDerivAt_const_mul c).const_add m).deriv
  have hc := (band_strain_curvature_positive M T T hA hb hz).mpr (mul_self_pos.mpr hT)
  rw [h0.deriv.deriv_eq,hd,deriv_const,mul_zero] at hc
  exact (lt_irrefl _) hc

end LeanPF.PlaneStress
