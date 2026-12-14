module

public import LeanPF.PlaneStress.BoundaryPotential
public import LeanPF.PlaneStress.MovingMaximum
public import LeanPF.PlaneStress.Obstruction
public import LeanPF.PlaneStress.LocalCompatibility

/-! Rigidity for the regularity of the original all-sections corollary.
No horizontal derivative of the transverse normal stress is used. -/

@[expose] public section
namespace LeanPF.PlaneStress
open LeanPF.Wu Set Real Filter MeasureTheory
open scoped Topology

variable {L H ν A b z T : ℝ} {u v : Field2} {S : ℝ → ℝ → Sym2} {p : Field2}

/-- Inside a smaller open rectangle the primitive vanishes identically.
Differentiating in depth recovers the actual axial stress. -/
theorem PotentialStrip.axial_patch {a b s K : ℝ}
    (h : PotentialStrip S T H a b s K) (hab : a < b) (hs : 0 < s)
    (hsH : s < H) (hk : 0 < K) :
    ∃ x₀ r y₀ : ℝ, 0 < r ∧ Ioo (x₀ - r) (x₀ + r) ⊆ Icc a b ∧ y₀ ∈ Ioo (-H) H ∧
      ∀ x ∈ Ioo (x₀ - r) (x₀ + r), ∀ y ∈ Ioo y₀ H, (S x y).xx = T := by
  let x₀ := (a+b)/2
  let r := (b-a)/4
  let d := min s (r/K)
  have hr : 0 < r := by unfold r; linarith
  have hd : 0 < d := lt_min hs (div_pos hr hk)
  have hd' : d ≤ s := min_le_left _ _
  have hdx : d*K ≤ r := (le_div_iff₀ hk).mp (min_le_right s (r/K))
  have hl : x₀ - r = a + r := by unfold x₀ r; ring
  have hu : x₀ + r = b - r := by unfold x₀ r; ring
  have sub : Ioo (x₀ - r) (x₀ + r) ⊆ Icc a b := by
    rw [hl,hu]
    exact fun _ hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine ⟨x₀,r,H-d,hr,sub,⟨by linarith,by linarith⟩,?_⟩
  intro x hx y hy
  have htime : H-y ∈ Ioo (0 : ℝ) d := ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have vanish : boundaryPotential S T H x =ᶠ[𝓝 (H-y)] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds htime] with t ht
    have hts : t ∈ Icc (0 : ℝ) s := ⟨ht.1.le,ht.2.le.trans hd'⟩
    have htK : K*t < r := by
      rw [mul_comm]
      exact (mul_lt_mul_of_pos_right ht.2 hk).trans_le hdx
    exact le_antisymm (shrinking_maximum (X := fun u t => -(S u (H-t)).xy)
      (F := fun u t => T-(S u (H-t)).xx) hk h.cont h.normal h.base h.dx h.dt h.bound
      hts (by linarith [hx.1]) (by linarith [hx.2])) (h.nonneg x (sub hx) t hts)
  have e := (h.dt x (sub hx) (H-y) ⟨htime.1,htime.2.le.trans hd'⟩).unique
    ((hasDerivAt_const (H-y) (0 : ℝ)).congr_of_eventuallyEq vanish)
  rw [sub_sub_cancel] at e
  exact (sub_eq_zero.mp e).symm

/-- A positive tensile level, the characteristic determinant and free-side
equilibrium force a uniaxial top patch. This statement does not require the
stress to come from a compatible displacement or any damage field. -/
theorem free_uniaxial_patch (hL : 0 < L) (hH : 0 < H) (hT : 0 < T)
    (hfree : FreeSideEquilibrium L H S)
    (hc : ∀ x ∈ Ioo (-L) L, ContinuousOn (fun y => (S x y).xx) (Icc (-H) H))
    (hp : Continuous (Function.uncurry p))
    (hd : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      HasDerivAt (fun t => (S t y).xx) (p x y) x)
    (hn : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H, 0 ≤ T - (S x y).xx)
    (he : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      (T - (S x y).xx) * (T - (S x y).yy) = (S x y).xy ^ 2) :
    ∃ x₀ r y₀ : ℝ, 0 < r ∧ Ioo (x₀ - r) (x₀ + r) ⊆ Ioo (-L) L ∧ y₀ ∈ Ioo (-H) H ∧
      ∀ x ∈ Ioo (x₀ - r) (x₀ + r), ∀ y ∈ Ioo y₀ H, S x y = ⟨T, 0, 0⟩ := by
  obtain ⟨a,b,s,K,ha,hab,hb,hs,hsH,hk,strip⟩ :=
    boundary_potential_strip hL hH hT hfree hc hp hd hn he
  obtain ⟨x₀,r,y₀,hr,sub,hy₀,ax⟩ := strip.axial_patch hab hs hsH hk
  have xx : Ioo (x₀ - r) (x₀ + r) ⊆ Ioo (-L) L :=
    fun _ hx => ⟨ha.trans_le (sub hx).1,(sub hx).2.trans_lt hb⟩
  have yy : Ioo y₀ H ⊆ Ioo (-H) H := Ioo_subset_Ioo hy₀.1.le le_rfl
  have shear (x : ℝ) (hx : x ∈ Ioo (x₀ - r) (x₀ + r)) (y : ℝ) (hy : y ∈ Ioo y₀ H) :
      (S x y).xy = 0 := by
    have h := he x (xx hx) y (yy hy)
    rw [ax x hx y hy,sub_self,zero_mul] at h
    exact sq_eq_zero_iff.mp h.symm
  refine ⟨x₀,r,y₀,hr,xx,hy₀,?_⟩
  intro x hx y hy
  have normal : (S x y).yy = 0 := by
    have hcont := (hfree.normal x (xx hx)).mono
      (Icc_subset_Icc (yy hy).1.le (le_refl H))
    refine (uniform_stress hy.2 hcont ?_).symm.trans (hfree.top x (xx hx)).2
    intro t ht
    have hi : t ∈ Ioo y₀ H := ⟨hy.1.trans ht.1,ht.2⟩
    obtain ⟨d,dx,dy⟩ := hfree.divY x (xx hx) t (yy hi)
    have hzero : (fun u => (S u t).xy) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu using shear u hu t hi
    have e := dx.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hzero)
    simpa only [e,neg_zero] using dy
  change (⟨(S x y).xx, (S x y).yy, (S x y).xy⟩ : Sym2) = _
  rw [ax x hx y hy,normal,shear x hx y hy]

/-- Exactly the hypotheses of free_rankine_all_sections are inconsistent.
In particular no assumption on a resultant, a transverse horizontal derivative,
or an already uniaxial patch is made here. -/
theorem free_rankine_all_sections_impossible (M : Material) (hL : 0 < L) (hH : 0 < H)
    (hfit : L ≤ b * π / 2) (hν : Valid ν) (hν0 : ν ≠ 0)
    (hA : 0 < A) (hb : 0 < b) (hz : z ∈ Ioo (0 : ℝ) 1)
    (h : SliceDifferentiable L H u v) (hfree : FreeSideEquilibrium L H S)
    (hs : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      S x y = stress M ν A (D b z x) (strain u v x y))
    (hc : ∀ x ∈ Ioo (-L) L, ContinuousOn (fun y => (S x y).xx) (Icc (-H) H))
    (ha : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      M.G / (π * b) * (deriv α (D b z x) - 2 * b ^ 2 * deriv (deriv (D b z)) x) =
        rankine M ν A (D b z x) (strain u v x y))
    {p : Field2} (hp : Continuous (Function.uncurry p))
    (hd : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      HasDerivAt (fun t => (S t y).xx) (p x y) x) : False := by
  let F := strength M b A * z
  have hf : 0 < F := mul_pos (strength_pos M hb hA) hz.1
  have hn (x) (hx : x ∈ Ioo (-L) L) (y) (hy : y ∈ Ioo (-H) H) :
      0 ≤ F - (S x y).xx := by
    rw [hs x hx y hy]
    exact sub_nonneg.mpr (active_axial_bound M hν hA hb hz
      ((abs_lt.mpr hx).trans_le hfit) (ha x hx y hy))
  have he (x) (hx : x ∈ Ioo (-L) L) (y) (hy : y ∈ Ioo (-H) H) :
      (F - (S x y).xx) * (F - (S x y).yy) = (S x y).xy ^ 2 := by
    rw [hs x hx y hy]
    exact active_determinant M hν hA hb hz ((abs_lt.mpr hx).trans_le hfit) (ha x hx y hy)
  obtain ⟨x₀,r,y₀,hr,sub,hy₀,uni⟩ := free_uniaxial_patch hL hH hf hfree hc hp hd hn he
  apply local_uniaxial_obstruction M hL hH hν hν0 hA hb hz h hr sub hfit hy₀
  intro x hx y hy
  exact (hs x (sub hx) y ⟨hy₀.1.trans hy.1,hy.2⟩).symm.trans (uni x hx y hy)

end LeanPF.PlaneStress
