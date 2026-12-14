module

public import LeanPF.Wu2018.Constitutive
public import LeanPF.Wu2018.Bar

/-! Wu & Nguyen (2018), (2.17)–(2.21). Symmetric in-plane tensors store
tensorial shear. The third principal stress in plane stress is zero. -/

@[expose] public section
namespace LeanPF.PlaneStress
open Real Set LeanPF.Wu

structure Sym2 where
  xx : ℝ
  yy : ℝ
  xy : ℝ

abbrev Field2 := ℝ → ℝ → ℝ

noncomputable def strain (u v : Field2) (x y : ℝ) : Sym2 :=
  ⟨deriv (fun t => u t y) x, deriv (v x) y,
    (deriv (u x) y + deriv (fun t => v t y) x)/2⟩

def Valid (ν : ℝ) : Prop := ν ∈ Ico (0 : ℝ) (1/2)
noncomputable def q (ν : ℝ) := 1 - ν^2

noncomputable def effective (M : Material) (ν : ℝ) (e : Sym2) : Sym2 :=
  ⟨M.E / q ν * (e.xx + ν*e.yy), M.E / q ν * (e.yy + ν*e.xx),
   M.E / (1+ν) * e.xy⟩

noncomputable def stress (M : Material) (ν A d : ℝ) (e : Sym2) : Sym2 :=
  let S := effective M ν e
  ⟨omega A d * S.xx, omega A d * S.yy, omega A d * S.xy⟩

noncomputable def major (s : Sym2) : ℝ :=
  (s.xx + s.yy + √((s.xx-s.yy)^2 + 4*s.xy^2))/2

noncomputable def elastic (M : Material) (ν : ℝ) (e : Sym2) :=
  let S := effective M ν e
  (S.xx*e.xx + S.yy*e.yy + 2*S.xy*e.xy)/2

noncomputable def rankine (M : Material) (ν A d : ℝ) (e : Sym2) :=
  -deriv (omega A) d * (max (major (effective M ν e)) 0)^2 / (2*M.E)

noncomputable def associated (M : Material) (ν A d : ℝ) (e : Sym2) :=
  -deriv (omega A) d * elastic M ν e

noncomputable def axial (M : Material) (ν A T d : ℝ) :=
  q ν * T / M.E * (1 / omega A d)

variable {ν A d T : ℝ}

theorem q_pos (hν : Valid ν) : 0 < q ν := by
  unfold q
  nlinarith [hν.1, hν.2]

theorem intact_stiffness (hA : 0 < A) (hd : d ∈ Ico (0 : ℝ) 1) : 0 < omega A d := by
  rw [← (omega_endpoints hA).2]
  exact omega_strict hA ⟨hd.1,hd.2.le⟩ ⟨zero_le_one,le_rfl⟩ hd.2

/-- The larger root of the in-plane characteristic equation. -/
theorem principal_max (s : Sym2) :
    IsGreatest {r : ℝ | (r-s.xx)*(r-s.yy) - s.xy^2 = 0} (major s) := by
  have hs := Real.sq_sqrt (show 0 ≤ (s.xx-s.yy)^2+4*s.xy^2 by positivity)
  constructor
  · change (major s - s.xx)*(major s - s.yy) - s.xy^2 = 0
    unfold major
    linarith only [hs]
  intro r hr
  change (r-s.xx)*(r-s.yy) - s.xy^2 = 0 at hr
  have e : (2*r-s.xx-s.yy)^2 = (s.xx-s.yy)^2 + 4*s.xy^2 := by linarith only [hr]
  unfold major
  rw [← e, Real.sqrt_sq_eq_abs]
  linarith [le_abs_self (2*r-s.xx-s.yy)]

theorem constraint_stress (M : Material) (hν : Valid ν) (hA : 0 < A)
    (hd : d ∈ Ico (0 : ℝ) 1) (T : ℝ) :
    effective M ν ⟨axial M ν A T d,0,0⟩ = ⟨T / omega A d,ν*(T / omega A d),0⟩ ∧
    stress M ν A d ⟨axial M ν A T d,0,0⟩ = ⟨T,ν*T,0⟩ := by
  have hq := q_pos hν
  have he := M.Epos
  have hw := intact_stiffness hA hd
  have h : effective M ν ⟨axial M ν A T d,0,0⟩ = ⟨T / omega A d,ν*(T / omega A d),0⟩ := by
    simp only [effective, axial, mul_zero, add_zero, zero_add, Sym2.mk.injEq]
    exact ⟨by field_simp,by field_simp,True.intro⟩
  refine ⟨h,?_⟩
  simp only [stress, h, Sym2.mk.injEq, mul_zero]
  exact ⟨by field_simp,by field_simp,True.intro⟩

theorem principal_order (M : Material) (hν : Valid ν) (hA : 0 < A)
    (hd : d ∈ Ico (0 : ℝ) 1) (hT : 0 ≤ T) :
    max (major (effective M ν ⟨axial M ν A T d,0,0⟩)) 0 = T / omega A d := by
  have ht := div_nonneg hT (intact_stiffness hA hd).le
  have h : ν*(T/omega A d) ≤ T/omega A d :=
    mul_le_of_le_one_left ht (by linarith [hν.2])
  rw [(constraint_stress M hν hA hd T).1]
  simp only [major, zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,
    Real.sqrt_sq (sub_nonneg.mpr h)]
  rw [show (T/omega A d+ν*(T/omega A d)+(T/omega A d-ν*(T/omega A d)))/2 =
    T/omega A d by ring, max_eq_left ht]

/-- Differentiating the actual degradation factor, away from the singular endpoint. -/
theorem constrained_rankine_reduction (M : Material) (hν : Valid ν) (hA : 0 < A)
    (hd : d ∈ Ico (0 : ℝ) 1) (hT : 0 ≤ T) :
    rankine M ν A d ⟨axial M ν A T d,0,0⟩ =
      T^2/(2*M.E) * deriv (phi A) d := by
  have he := M.Epos
  have hy := sub_pos.mpr hd.2
  have ha : 0 < (1-d)^2 + A*α d := add_pos_of_pos_of_nonneg (sq_pos_of_pos hy)
    (mul_nonneg hA.le (alpha_mem_Icc ⟨hd.1, hd.2.le⟩).1)
  rw [rankine, principal_order M hν hA hd hT, (omega_deriv hA ⟨hd.1, hd.2.le⟩).deriv,
    (phi_hasDerivAt A hd.2).deriv]
  unfold omega
  field_simp

/-- Actual thermodynamic driving force and prescribed hybrid driving force. -/
theorem variational_rankine_comparison (M : Material) (hν : Valid ν) (hA : 0 < A)
    (hd : d ∈ Ico (0 : ℝ) 1) (hT : 0 ≤ T) :
    associated M ν A d ⟨axial M ν A T d,0,0⟩ =
      q ν * rankine M ν A d ⟨axial M ν A T d,0,0⟩ ∧
    0 ≤ associated M ν A d ⟨axial M ν A T d,0,0⟩ := by
  have he := M.Epos
  have hw := intact_stiffness hA hd
  have h : associated M ν A d ⟨axial M ν A T d,0,0⟩ =
      q ν * rankine M ν A d ⟨axial M ν A T d,0,0⟩ := by
    rw [associated, rankine, principal_order M hν hA hd hT]
    simp only [elastic,(constraint_stress M hν hA hd T).1, mul_zero, add_zero]
    unfold axial
    field_simp
  refine ⟨h,?_⟩
  rw [h,constrained_rankine_reduction M hν hA hd hT, (phi_hasDerivAt A hd.2).deriv]
  have hq := q_pos hν
  have hy := sub_pos.mpr hd.2
  positivity

/-- Inverse plane-stress law for a *specified* uniaxial nominal stress field. -/
theorem uniaxial_strain (M : Material) (hν : Valid ν) (hA : 0 < A)
    (hd : d ∈ Ico (0 : ℝ) 1) {e : Sym2} (h : stress M ν A d e = ⟨T, 0, 0⟩) :
    e.xx = T/(M.E * omega A d) ∧ e.yy = -ν*(T/(M.E * omega A d)) ∧ e.xy = 0 := by
  have he := M.Epos
  have hw := intact_stiffness hA hd
  have hq := q_pos hν
  have hp : 0 < 1+ν := by linarith [hν.1]
  simp only [stress,effective,Sym2.mk.injEq] at h
  obtain ⟨hx,hy,hs⟩ := h
  have h0 := (mul_ne_zero hw.ne' (div_pos he hq).ne')
  have hv := (mul_eq_zero.mp (show omega A d * (M.E/q ν) * (e.yy+ν*e.xx) = 0 by
    rw [mul_assoc,hy])).resolve_left h0
  rw [show e.yy = -ν*e.xx by linarith only [hv]] at hx
  rw [show e.xx+ν*(-ν*e.xx) = q ν*e.xx by unfold q; ring] at hx
  have ha : e.xx = T/(M.E * omega A d) := by
    rw [← hx]
    field_simp
  exact ⟨ha, by rw [← ha]; linarith only [hv],
    (mul_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hw.ne')).resolve_left (div_pos he hp).ne'⟩

end LeanPF.PlaneStress
