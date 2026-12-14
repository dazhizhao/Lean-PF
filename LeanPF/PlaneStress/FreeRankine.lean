module

public import LeanPF.PlaneStress.Compatibility
public import LeanPF.PlaneStress.Strip
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Section forces on a free strip with the prescribed active damage band

Only the interior of the active band is used. Rankine balance bounds the
largest principal stress and thus the axial stress. Attaining that bound on
average on every section would imply a forbidden uniform axial stress.
-/

@[expose] public section

namespace LeanPF.PlaneStress

open LeanPF.Wu Real Set MeasureTheory

variable {L H ν A b z : ℝ} {u v : Field2} {S : ℝ → ℝ → Sym2}

private theorem axial_le_major (s : Sym2) : s.xx ≤ major s := by
  have h : s.xx - s.yy ≤ √((s.xx - s.yy) ^ 2 + 4 * s.xy ^ 2) := by
    refine (le_abs_self _).trans ?_
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  unfold major
  linarith

/-- The positive part of the nominal maximum principal stress is determined
by the scalar driving force at fixed damage. -/
theorem rankine_stress_level (M : Material) (hν : Valid ν) (hA : 0 < A)
    {d T : ℝ} (hd : d ∈ Ico (0 : ℝ) 1) (hT : 0 ≤ T) {e : Sym2}
    (he : rankine M ν A d e = rankine M ν A d ⟨axial M ν A T d, 0, 0⟩) :
    omega A d * max (major (effective M ν e)) 0 = T := by
  have hw := intact_stiffness hA hd
  have hp : 0 < -deriv (omega A) d := by
    rw [(omega_deriv hA (Ico_subset_Icc_self hd)).deriv]
    have ht := sub_pos.mpr hd.2
    have hm : 0 ≤ A * α d :=
      mul_nonneg hA.le (alpha_mem_Icc (Ico_subset_Icc_self hd)).1
    rw [← neg_div, ← neg_mul, ← neg_mul, neg_neg]
    positivity
  unfold rankine at he
  rw [principal_order M hν hA hd hT, div_left_inj₀ (mul_pos two_pos M.Epos).ne'] at he
  have h := (sq_eq_sq₀ (le_max_right _ 0) (div_nonneg hT hw.le)).mp
    (mul_left_cancel₀ hp.ne' he)
  rw [h, mul_div_cancel₀ _ hw.ne']

/-- The upper bound follows from the active equation for the actual strain.
No uniaxial stress or prescribed elastic displacement is assumed. -/
theorem active_axial_bound (M : Material) (hν : Valid ν) (hA : 0 < A) (hb : 0 < b)
    (hz : z ∈ Ioo (0 : ℝ) 1) {x y : ℝ} (hx : |x| < b * π / 2)
    (ha : M.G / (π * b) * (deriv α (D b z x) - 2 * b ^ 2 * deriv (deriv (D b z)) x) =
      rankine M ν A (D b z x) (strain u v x y)) :
    (stress M ν A (D b z x) (strain u v x y)).xx ≤ strength M b A * z := by
  have ht := mul_pos (strength_pos M hb hA) hz.1
  have hr := ha.symm.trans (D_active M hb hA hz
    (strip_drive M b 0 hν hA hz ht.le) x y hx)
  rw [driving, strip_strain M ν b 0 _ hA hz] at hr
  have hl := rankine_stress_level M hν hA (D_range b hz x) ht.le hr
  exact (mul_le_mul_of_nonneg_left
    ((axial_le_major _).trans (le_max_left _ _))
    (intact_stiffness hA (D_range b hz x)).le).trans_eq hl

private theorem section_saturation {f : ℝ → ℝ} {T : ℝ} (hH : 0 < H)
    (hc : ContinuousOn f (Icc (-H) H)) (hb : ∀ y ∈ Ioo (-H) H, f y ≤ T)
    (hr : 2 * H * T ≤ ∫ y in -H..H, f y) :
    ∀ y ∈ Ioo (-H) H, f y = T := by
  have h := neg_lt_self hH
  have hb' (y : ℝ) (hy : y ∈ Ioc (-H) H) : f y ≤ T := by
    apply le_on_closure (g := fun _ => T) hb _ continuousOn_const
    · rw [closure_Ioo h.ne]
      exact Ioc_subset_Icc_self hy
    rwa [closure_Ioo h.ne]
  intro y hy
  by_contra hn
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (g := fun _ => T) h hc continuousOn_const hb'
    ⟨y, Ioo_subset_Icc_self hy, lt_of_le_of_ne (hb y hy) hn⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, show H - -H = 2 * H by ring] at hi
  exact hi.not_ge hr

/-- Conditional strict inequality on some section under the weaker hypotheses.
Whether a field satisfying all these hypotheses exists remains open.
This implication alone gives no physical load prediction. -/
theorem free_rankine_resultant (M : Material) (hL : 0 < L) (hH : 0 < H)
    (hfit : L ≤ b * π / 2) (hν : Valid ν) (hν0 : ν ≠ 0)
    (hA : 0 < A) (hb : 0 < b) (hz : z ∈ Ioo (0 : ℝ) 1)
    (h : SliceDifferentiable L H u v) (hfree : FreeSideEquilibrium L H S)
    (hs : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      S x y = stress M ν A (D b z x) (strain u v x y))
    (hc : ∀ x ∈ Ioo (-L) L, ContinuousOn (fun y => (S x y).xx) (Icc (-H) H))
    (ha : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      M.G / (π * b) * (deriv α (D b z x) - 2 * b ^ 2 * deriv (deriv (D b z)) x) =
        rankine M ν A (D b z x) (strain u v x y)) :
    ∃ x ∈ Ioo (-L) L, (∫ y in -H..H, (S x y).xx) < 2 * H * (strength M b A * z) := by
  by_contra! hr
  have sat (x : ℝ) (hx : x ∈ Ioo (-L) L) :
      ∀ y ∈ Ioo (-H) H, (S x y).xx = strength M b A * z := by
    refine section_saturation hH (hc x hx) ?_ (hr x hx)
    intro y hy
    rw [hs x hx y hy]
    exact active_axial_bound M hν hA hb hz ((abs_lt.mpr hx).trans_le hfit) (ha x hx y hy)
  have hy0 : (0 : ℝ) ∈ Ioo (-H) H := ⟨neg_lt_zero.mpr hH,hH⟩
  have h0 : (S 0 0).xx ≠ 0 := by
    rw [sat 0 ⟨neg_lt_zero.mpr hL,hL⟩ 0 hy0]
    exact (mul_pos (strength_pos M hb hA) hz.1).ne'
  obtain ⟨x,hx,y,hy,hne⟩ :=
    free_side_uniform_axial_obstruction M hL hH hν hν0 hA hb hz h hfree hs h0
  exact hne ((sat x hx y hy).trans (sat x hx 0 hy0).symm)

/-- Conservation of the axial resultant. Only the axial derivative of
the normal stress needs a continuous extension for this Fubini argument. -/
theorem FreeSideEquilibrium.resultant_eq (hfree : FreeSideEquilibrium L H S)
    (hH : 0 < H) (hc : ∀ x ∈ Ioo (-L) L, ContinuousOn (fun y => (S x y).xx) (Icc (-H) H))
    {p : Field2} (hp : Continuous (Function.uncurry p))
    (hd : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      HasDerivAt (fun t => (S t y).xx) (p x y) x)
    {a c : ℝ} (ha : a ∈ Ioo (-L) L) (hc' : c ∈ Ioo (-L) L) :
    (∫ y in -H..H, (S c y).xx) = ∫ y in -H..H, (S a y).xx := by
  have hy := (neg_lt_self hH).le
  have hm (x : ℝ) (hx : x ∈ uIcc a c) : x ∈ Ioo (-L) L := by
    rcases mem_uIcc.mp hx with h | h
    · exact ⟨ha.1.trans_le h.1,h.2.trans_lt hc'.2⟩
    · exact ⟨hc'.1.trans_le h.1,h.2.trans_lt ha.2⟩
  have hxint (y : ℝ) (h : y ∈ Ioo (-H) H) :
      (∫ x in a..c, p x y) = (S c y).xx - (S a y).xx := by
    have hxy : Continuous (fun x => p x y) :=
      hp.comp (continuous_id.prodMk continuous_const)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hd x (hm x hx) y h) (hxy.intervalIntegrable a c)
  have hyint (x : ℝ) (hx : x ∈ Ioo (-L) L) : (∫ y in -H..H, p x y) = 0 := by
    have hxy : Continuous (p x) := hp.comp (continuous_const.prodMk continuous_id)
    have he (y : ℝ) (h : y ∈ Ioo (-H) H) :
        HasDerivAt (fun t => (S x t).xy) (-p x y) y := by
      obtain ⟨q,hq,hs⟩ := hfree.divX x hx y h
      rwa [← hq.unique (hd x hx y h)]
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy (hfree.shear x hx)
      he (hxy.neg.intervalIntegrable _ _)
    rw [(hfree.top x hx).1,(hfree.bottom x hx).1,sub_zero] at hi
    simpa using hi
  have hint : IntegrableOn (Function.uncurry p) (uIoc a c ×ˢ uIoc (-H) H) :=
    (hp.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub
    ((hc c hc').intervalIntegrable_of_Icc hy) ((hc a ha).intervalIntegrable_of_Icc hy)]
  calc
    _ = ∫ y in -H..H, ∫ x in a..c, p x y := by
      apply intervalIntegral.integral_congr_uIoo
      rw [uIoo_of_le hy]
      exact fun y h => (hxint y h).symm
    _ = ∫ x in a..c, ∫ y in -H..H, p x y :=
      (intervalIntegral_intervalIntegral_swap hint).symm
    _ = 0 := by
      rw [← intervalIntegral.integral_zero (a := a) (b := c)]
      exact intervalIntegral.integral_congr (fun x hx => hyint x (hm x hx))

/-- The hypotheses are inconsistent by `free_rankine_all_sections_impossible`. This vacuous bound does not predict a physical force. -/
theorem free_rankine_all_sections (M : Material) (hL : 0 < L) (hH : 0 < H)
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
      HasDerivAt (fun t => (S t y).xx) (p x y) x) :
    ∀ x ∈ Ioo (-L) L, (∫ y in -H..H, (S x y).xx) < 2 * H * (strength M b A * z) := by
  obtain ⟨a,ha',hstrict⟩ :=
    free_rankine_resultant M hL hH hfit hν hν0 hA hb hz h hfree hs hc ha
  intro x hx
  exact (hfree.resultant_eq hH hc hp hd ha' hx).trans_lt hstrict

end LeanPF.PlaneStress
