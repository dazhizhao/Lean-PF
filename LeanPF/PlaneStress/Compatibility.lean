module

public import LeanPF.PlaneStress.Constitutive
public import LeanPF.Wu2018.Profile
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Kinematic compatibility of the uniaxial stress ansatz

The strip is the open rectangle (-L,L) × (-H,H). In this file x and y are
physical coordinates. The displacement components are u(x,y), v(x,y).
The prescribed strains have εxx = e(x), εyy = -ν e(x), εxy = 0 throughout
the open rectangle. These are interior conditions, stronger than free sides.

The proof uses first derivatives of coordinate slices only. No continuity of
mixed derivatives or prior differentiability of e is assumed.
-/

@[expose] public section
namespace LeanPF.PlaneStress

open LeanPF.Wu Real Set Filter
open scoped Topology

variable {L H ν T A b z : ℝ} {e : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- The three strain identities on coordinate slices, with the shear
encoded by two existing partial derivatives of opposite sign. -/
structure UniaxialSlices (L H ν : ℝ) (e : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) : Prop where
  ux : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H, HasDerivAt (fun t => u t y) (e x) x
  vy : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H, HasDerivAt (v x) (-ν * e x) y
  shear : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
    ∃ g : ℝ, HasDerivAt (u x) g y ∧ HasDerivAt (fun t => v t y) (-g) x

private theorem slice_increment {l c x : ℝ} {f : ℝ → ℝ} (hl : 0 < l)
    (hd : ∀ t ∈ Ioo (-l) l, HasDerivAt f c t) (hx : x ∈ Ioo (-l) l) :
    f x - f 0 = c * x := by
  let g := fun t => f t - c * t
  have h (t : ℝ) (ht : t ∈ Ioo (-l) l) : HasDerivAt g 0 t := by
    simpa only [sub_self] using! (hd t ht).sub (hasDerivAt_const_mul c)
  have h0 : (0 : ℝ) ∈ Ioo (-l) l := ⟨neg_lt_zero.mpr hl, hl⟩
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero (f := g) isPreconnected_Ioo
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (h t ht).deriv) hx h0
  dsimp only [g] at he
  linarith

/-- Axial increments are identical at all heights. Therefore the transverse
derivative of u is independent of x, and v is affine in x at each y. -/
theorem UniaxialSlices.transverse_affine (h : UniaxialSlices L H ν e u v)
    (hL : 0 < L) (hH : 0 < H) {x y : ℝ} (hx : x ∈ Ioo (-L) L) (hy : y ∈ Ioo (-H) H) :
    v x y - v 0 y = -deriv (u 0) y * x := by
  have hx0 : (0 : ℝ) ∈ Ioo (-L) L := ⟨neg_lt_zero.mpr hL, hL⟩
  have hy0 : (0 : ℝ) ∈ Ioo (-H) H := ⟨neg_lt_zero.mpr hH, hH⟩
  apply slice_increment (f := fun t => v t y) hL _ hx
  intro t ht
  have hdiff : (fun r => u t r - u 0 r) =ᶠ[𝓝 y] fun _ => u t 0 - u 0 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with r hr
    have hi (s : ℝ) (hs : s ∈ Ioo (-L) L) :
        HasDerivAt (fun s => u s r - u s 0) 0 s := by
      simpa only [sub_self] using! (h.ux s hs r hr).sub (h.ux s hs 0 hy0)
    have hi' := slice_increment hL hi ht
    linarith
  obtain ⟨g, hg, hv⟩ := h.shear t ht y hy
  obtain ⟨k, hk, _⟩ := h.shear 0 hx0 y hy
  have hzero := (hasDerivAt_const y (u t 0 - u 0 0)).congr_of_eventuallyEq hdiff
  have he : g = k := sub_eq_zero.mp ((hg.sub hk).unique hzero)
  rw [hk.deriv, ← he]
  exact hv

/-- Saint-Venant compatibility in finite-difference form. Multiplying e by
ν keeps this statement valid for ν = 0 as well. -/
theorem uniaxial_compatibility (hL : 0 < L) (hH : 0 < H)
    (h : UniaxialSlices L H ν e u v) :
    ∃ c : ℝ, ∀ x ∈ Ioo (-L) L, ν * e x = ν * e 0 + c * x := by
  have hx0 : (0 : ℝ) ∈ Ioo (-L) L := ⟨neg_lt_zero.mpr hL, hL⟩
  have hy0 : (0 : ℝ) ∈ Ioo (-H) H := ⟨neg_lt_zero.mpr hH, hH⟩
  let y := H / 2
  have hp : 0 < y := half_pos hH
  have hy : y ∈ Ioo (-H) H := ⟨(neg_lt_zero.mpr hH).trans hp, half_lt_self hH⟩
  refine ⟨(deriv (u 0) y - deriv (u 0) 0) / y, fun x hx => ?_⟩
  have hxy := h.transverse_affine hL hH hx hy
  have hx' := h.transverse_affine hL hH hx hy0
  have hvx := slice_increment hH (h.vy x hx) hy
  have hv0 := slice_increment hH (h.vy 0 hx0) hy
  field_simp
  linarith only [hxy, hx', hvx, hv0]

/-- The classical second-order compatibility identity follows locally,
without taking any mixed derivatives of the displacement. -/
theorem uniaxial_compatibility_second (hL : 0 < L) (hH : 0 < H)
    (h : UniaxialSlices L H ν e u v) {x : ℝ} (hx : x ∈ Ioo (-L) L) :
    ν * deriv (deriv e) x = 0 := by
  obtain ⟨c, hc⟩ := uniaxial_compatibility hL hH h
  have he : (fun t => ν * deriv e t) =ᶠ[𝓝 x] fun _ => c := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    have heq : (fun w => ν * e w) =ᶠ[𝓝 t] fun w => ν * e 0 + c * w := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with w hw using hc w hw
    have hd := heq.deriv_eq
    rw [deriv_const_mul_field] at hd
    exact hd.trans (((hasDerivAt_const_mul c).const_add (ν * e 0)).deriv)
  rw [← deriv_const_mul_field, he.deriv_eq, deriv_const]

/-- For continuous e the affine condition is also sufficient. The quadratic
term in y exactly cancels the transverse shear created by the x dependence of v. -/
theorem uniaxial_compatibility_iff (hL : 0 < L) (hH : 0 < H) (he : Continuous e) :
    (∃ u v, UniaxialSlices L H ν e u v) ↔
      ∃ c : ℝ, ∀ x ∈ Ioo (-L) L, ν * e x = ν * e 0 + c * x := by
  constructor
  · rintro ⟨u, v, h⟩
    exact uniaxial_compatibility hL hH h
  rintro ⟨c, hc⟩
  let P := fun x => ∫ t in (0 : ℝ)..x, e t
  have hp (x : ℝ) : HasDerivAt P (e x) x :=
    intervalIntegral.integral_hasDerivAt_right (he.intervalIntegrable _ _)
      he.aestronglyMeasurable.stronglyMeasurableAtFilter he.continuousAt
  refine ⟨fun x y => P x + c / 2 * y ^ 2,
    fun x y => -(ν * e 0 + c * x) * y, ?_, ?_, ?_⟩
  · intro x _ y _
    exact (hp x).add_const _
  · intro x hx y _
    rw [neg_mul, hc x hx]
    exact hasDerivAt_const_mul _
  · intro x _ y _
    refine ⟨c * y, ?_, ?_⟩
    · convert! ((((hasDerivAt_id' y).pow 2).const_mul (c / 2)).const_add (P x)) using 1
      ring
    · convert! (((hasDerivAt_const_mul c (x := x)).const_add (ν * e 0)).neg.mul_const y)
        using 1
      ring

/-- A mirror pair of sections suffices to rule out any nonconstant even
strain profile if the Poisson ratio is nonzero. -/
theorem UniaxialSlices.mirror (h : UniaxialSlices L H ν e u v)
    (hL : 0 < L) (hH : 0 < H) (hν : ν ≠ 0)
    {x : ℝ} (hx : x ∈ Ioo (-L) L) (he : e (-x) = e x) : e x = e 0 := by
  obtain ⟨c, hc⟩ := uniaxial_compatibility hL hH h
  have hm := hc (-x) ⟨neg_lt_neg hx.2, neg_lt.mp hx.1⟩
  rw [he] at hm
  apply mul_left_cancel₀ hν
  linarith only [hm, hc x hx]

private theorem band_range (hz : z ∈ Ioc (0 : ℝ) 1) (t : ℝ) :
    bandProfile z t ∈ Ico (0 : ℝ) 1 := by
  unfold bandProfile
  split
  · exact ⟨(profile_mem_Icc hz.1.le hz.2 t).1, profile_lt_one hz.1 hz.2 t⟩
  simp

/-- The central damage is strictly larger than the damage at every positive
distance from the centre, whether inside or outside the active band. -/
theorem band_center_strict (hz : z ∈ Ioo (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) :
    bandProfile z t < bandProfile z 0 := by
  have h0 : bandProfile z 0 = 1 - z := by
    simp [bandProfile,pi_div_two_pos.le,profile_center hz.1.le]
  rw [h0]
  unfold bandProfile
  split
  · rename_i hin
    rw [abs_of_pos ht] at hin
    have hs := sin_pos_of_mem_Ioo (show t ∈ Ioo (0 : ℝ) π from
      ⟨ht, hin.trans_lt (half_lt_self pi_pos)⟩)
    have ha : 0 < 1 - z ^ 2 := by nlinarith [hz.1,hz.2]
    have hrad : z ^ 2 < 1 - (1 - z ^ 2) * cos t ^ 2 := by
      rw [cos_sq']
      linarith only [mul_pos ha (sq_pos_of_pos hs)]
    have hroot := sqrt_lt_sqrt (sq_nonneg z) hrad
    rw [sqrt_sq hz.1.le] at hroot
    exact sub_lt_sub_left hroot 1
  exact sub_pos.mpr hz.2

/-- No rectangle centred on the band, however short, admits this uniaxial
interior plane-stress field for a nonzero load and nonzero Poisson ratio.
The conclusion imposes no restriction on solutions with a different stress field. -/
theorem band_strain_obstruction (M : Material) (hL : 0 < L) (hH : 0 < H)
    (hν : ν ≠ 0) (hT : T ≠ 0) (hA : 0 < A) (hb : 0 < b)
    (hz : z ∈ Ioo (0 : ℝ) 1)
    (h : UniaxialSlices L H ν (fun x => T / (M.E * omega A (bandProfile z (x / b)))) u v) :
    False := by
  let x := L / 2
  have hx : 0 < x := half_pos hL
  have hxl : x ∈ Ioo (-L) L :=
    ⟨(neg_lt_zero.mpr hL).trans hx, half_lt_self hL⟩
  have he := h.mirror hL hH hν hxl (by simp [neg_div,bandProfile,profile_even])
  rw [zero_div] at he
  have hw (t : ℝ) := mul_pos M.Epos (intact_stiffness hA (band_range (Ioo_subset_Ioc_self hz) t))
  have hω := (div_eq_div_iff (hw (x / b)).ne' (hw 0).ne').mp he
  have heq := mul_left_cancel₀ M.Epos.ne' (mul_left_cancel₀ hT hω)
  have hr (t : ℝ) := Ico_subset_Icc_self (band_range (Ioo_subset_Ioc_self hz) t)
  exact (omega_strict hA (hr (x / b)) (hr 0) (band_center_strict hz (div_pos hx hb))).ne heq

/-- Separate classical differentiability at every interior point, with no
hypothesis on mixed partials or on the behaviour at the exterior boundary. -/
def SliceDifferentiable (L H : ℝ) (u v : Field2) : Prop :=
  ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
    DifferentiableAt ℝ (fun t => u t y) x ∧ DifferentiableAt ℝ (u x) y ∧
    DifferentiableAt ℝ (fun t => v t y) x ∧ DifferentiableAt ℝ (v x) y

/-- Use the plane-stress constitutive law in both directions. The stress
condition is imposed throughout the rectangle, not inferred from its edges. -/
theorem uniaxial_stress_iff (M : Material) (hν : Valid ν) (hA : 0 < A)
    {d : ℝ → ℝ} (hd : ∀ x ∈ Ioo (-L) L, d x ∈ Ico (0 : ℝ) 1) :
    (SliceDifferentiable L H u v ∧
      ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
        stress M ν A (d x) (strain u v x y) = ⟨T, 0, 0⟩) ↔
    UniaxialSlices L H ν (fun x => T / (M.E * omega A (d x))) u v := by
  constructor
  · rintro ⟨h, hs⟩
    have hi (x : ℝ) (hx : x ∈ Ioo (-L) L) (y : ℝ) (hy : y ∈ Ioo (-H) H) :=
      uniaxial_strain M hν hA (hd x hx) (hs x hx y hy)
    constructor
    · intro x hx y hy
      exact (h x hx y hy).1.hasDerivAt.congr_deriv (hi x hx y hy).1
    · intro x hx y hy
      exact (h x hx y hy).2.2.2.hasDerivAt.congr_deriv (hi x hx y hy).2.1
    · intro x hx y hy
      obtain ⟨_,hu,hv,_⟩ := h x hx y hy
      have hxy := (hi x hx y hy).2.2
      simp only [strain] at hxy
      exact ⟨_,hu.hasDerivAt,hv.hasDerivAt.congr_deriv (by linarith only [hxy])⟩
  intro h
  constructor
  · intro x hx y hy
    obtain ⟨_, h1, h2⟩ := h.shear x hx y hy
    exact ⟨(h.ux x hx y hy).differentiableAt, h1.differentiableAt,
      h2.differentiableAt, (h.vy x hx y hy).differentiableAt⟩
  intro x hx y hy
  let a := T / (M.E * omega A (d x))
  obtain ⟨g, h1, h2⟩ := h.shear x hx y hy
  have he : strain u v x y = ⟨a, -ν * a, 0⟩ := by
    rw [strain, (h.ux x hx y hy).deriv, (h.vy x hx y hy).deriv, h1.deriv, h2.deriv]
    simp [a]
  rw [he]
  have hw := intact_stiffness hA (hd x hx)
  have hq := q_pos hν
  have hM := M.Epos
  simp only [stress, effective, Sym2.mk.injEq, mul_zero]
  rw [show a + ν * (-ν * a) = q ν * a by unfold q; ring,
    show -ν * a + ν * a = 0 by ring]
  exact ⟨by unfold a; field_simp, by simp, True.intro⟩

/-- The exact prescribed *nominal* stress cannot occur on the nontrivial
profile in any open rectangle containing its centre. In particular, this
also applies when bπ/2 < L. No damage evolution equation is needed. -/
theorem free_side_embedding_obstruction (M : Material) (hL : 0 < L) (hH : 0 < H)
    (hν : Valid ν) (hν0 : ν ≠ 0) (hT : T ≠ 0) (hA : 0 < A) (hb : 0 < b)
    (hz : z ∈ Ioo (0 : ℝ) 1) (h : SliceDifferentiable L H u v)
    (hs : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      stress M ν A (bandProfile z (x / b)) (strain u v x y) = ⟨T, 0, 0⟩) : False := by
  apply band_strain_obstruction (u := u) (v := v) M hL hH hν0 hT hA hb hz
  exact (uniaxial_stress_iff M hν hA
    (fun x _ => band_range (Ioo_subset_Ioc_self hz) (x / b))).mp ⟨h,hs⟩

/-- Exact classification for the prescribed interior stress and damage.
The two degenerate alternatives (zero traction or an intact strip) concern
elastic compatibility only, independently of any loading or damage law. -/
theorem free_side_embedding_iff (M : Material) (hL : 0 < L) (hH : 0 < H)
    (hν : Valid ν) (hA : 0 < A) (hb : 0 < b) (hz : z ∈ Ioc (0 : ℝ) 1) :
    (∃ u v, SliceDifferentiable L H u v ∧
      ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
        stress M ν A (bandProfile z (x / b)) (strain u v x y) = ⟨T, 0, 0⟩) ↔
    ν = 0 ∨ T = 0 ∨ z = 1 := by
  constructor
  · rintro ⟨u,v,h,hs⟩
    by_contra! hn
    exact free_side_embedding_obstruction M hL hH hν hn.1 hn.2.1 hA hb
      ⟨hz.1, lt_of_le_of_ne hz.2 hn.2.2⟩ h hs
  intro halt
  let d := fun x => bandProfile z (x / b)
  let e := fun x => T / (M.E * omega A (d x))
  have hd (x : ℝ) : d x ∈ Ico (0 : ℝ) 1 := band_range hz _
  have hd' : Continuous d :=
    (bandProfile_C1 hz.1 hz.2).1.continuous.comp (continuous_id.div_const b)
  have hw : Continuous (fun x => omega A (d x)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (omega_deriv hA (Ico_subset_Icc_self (hd x))).continuousAt.comp
      hd'.continuousAt
  have he : Continuous e := continuous_const.div (continuous_const.mul hw)
    (fun x => (mul_pos M.Epos (intact_stiffness hA (hd x))).ne')
  have h : ∃ c : ℝ, ∀ x ∈ Ioo (-L) L, ν * e x = ν * e 0 + c * x := by
    refine ⟨0,fun x _ => ?_⟩
    rcases halt with h | h | h
    · simp [h]
    · simp [e,h]
    · simp [e,d,h,bandProfile,profile]
  obtain ⟨u,v,hu⟩ := (uniaxial_compatibility_iff hL hH he).mpr h
  exact ⟨u,v,(uniaxial_stress_iff M hν hA (d := d) (fun x _ => hd x)).mpr hu⟩

/-- Strong equilibrium without body forces and zero traction on the two
horizontal faces. Each balance law specifies existing partial derivatives
whose sum is zero. The traces need only be continuous on vertical segments. -/
structure FreeSideEquilibrium (L H : ℝ) (S : ℝ → ℝ → Sym2) : Prop where
  divX : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H, ∃ p : ℝ,
    HasDerivAt (fun t => (S t y).xx) p x ∧ HasDerivAt (fun t => (S x t).xy) (-p) y
  divY : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H, ∃ p : ℝ,
    HasDerivAt (fun t => (S t y).xy) p x ∧ HasDerivAt (fun t => (S x t).yy) (-p) y
  shear : ∀ x ∈ Ioo (-L) L, ContinuousOn (fun y => (S x y).xy) (Icc (-H) H)
  normal : ∀ x ∈ Ioo (-L) L, ContinuousOn (fun y => (S x y).yy) (Icc (-H) H)
  bottom : ∀ x ∈ Ioo (-L) L, (S x (-H)).xy = 0 ∧ (S x (-H)).yy = 0
  top : ∀ x ∈ Ioo (-L) L, (S x H).xy = 0 ∧ (S x H).yy = 0

private theorem zero_from_trace {f : ℝ → ℝ} (hc : ContinuousOn f (Icc (-H) H))
    (h0 : f (-H) = 0) (hd : ∀ t ∈ Ioo (-H) H, HasDerivAt f 0 t)
    {y : ℝ} (hy : y ∈ Ioo (-H) H) : f y = 0 :=
  (uniform_stress hy.1 (hc.mono (Icc_subset_Icc le_rfl hy.2.le))
    (fun t ht => hd t ⟨ht.1, ht.2.trans hy.2⟩)).trans h0

/-- If the axial stress is uniform across each section, the first
balance makes shear affine in y. Its two zero traces give zero slope
and zero shear. The second balance then determines the transverse stress. -/
theorem FreeSideEquilibrium.uniaxial {S : ℝ → ℝ → Sym2} (h : FreeSideEquilibrium L H S)
    (hL : 0 < L) (hH : 0 < H)
    (hax : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H, (S x y).xx = (S x 0).xx) :
    ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H, S x y = ⟨(S 0 0).xx, 0, 0⟩ := by
  have hy0 : (0 : ℝ) ∈ Ioo (-H) H := ⟨neg_lt_zero.mpr hH, hH⟩
  have hfirst (x : ℝ) (hx : x ∈ Ioo (-L) L) :
      HasDerivAt (fun t => (S t 0).xx) 0 x ∧ ∀ y ∈ Ioo (-H) H, (S x y).xy = 0 := by
    obtain ⟨p,hp,_⟩ := h.divX x hx 0 hy0
    have hg (y : ℝ) (hy : y ∈ Ioo (-H) H) :
        HasDerivAt (fun t => (S x t).xy) (-p) y := by
      obtain ⟨q,hq,hs⟩ := h.divX x hx y hy
      have he : (fun t => (S t y).xx) =ᶠ[𝓝 x] (fun t => (S t 0).xx) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using hax t ht y hy
      have heq := hq.unique (hp.congr_of_eventuallyEq he)
      rwa [← heq]
    obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope (fun t => (S x t).xy) (fun _ => -p)
      (neg_lt_self hH) (h.shear x hx) hg
    rw [(h.top x hx).1,(h.bottom x hx).1,sub_zero,zero_div] at he
    exact ⟨hp.congr_deriv (neg_eq_zero.mp he),fun y hy =>
      zero_from_trace (h.shear x hx) (h.bottom x hx).1 (fun t ht => (hg t ht).congr_deriv he) hy⟩
  intro x hx y hy
  have hxx : (S x y).xx = (S 0 0).xx := by
    rw [hax x hx y hy]
    exact sub_eq_zero.mp ((slice_increment hL (fun t ht => (hfirst t ht).1) hx).trans
      (zero_mul x))
  have hyy : (S x y).yy = 0 := by
    apply zero_from_trace (h.normal x hx) (h.bottom x hx).2 _ hy
    intro t ht
    obtain ⟨p,hp,hn⟩ := h.divY x hx t ht
    have he : (fun w => (S w t).xy) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with w hw using (hfirst w hw).2 t ht
    have heq := hp.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he)
    simpa only [heq,neg_zero] using hn
  change (⟨(S x y).xx, (S x y).yy, (S x y).xy⟩ : Sym2) = _
  rw [hxx, hyy, (hfirst x hx).2 y hy]

/-- A nontrivial loaded band with free sides must have some variation of
axial stress across the height. The conclusion uses equilibrium, trace
conditions and the actual plane-stress law, independently of the crack drive. -/
theorem free_side_uniform_axial_obstruction (M : Material) (hL : 0 < L) (hH : 0 < H)
    (hν : Valid ν) (hν0 : ν ≠ 0) (hA : 0 < A) (hb : 0 < b)
    (hz : z ∈ Ioo (0 : ℝ) 1) (h : SliceDifferentiable L H u v)
    {S : ℝ → ℝ → Sym2} (hfree : FreeSideEquilibrium L H S)
    (hs : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      S x y = stress M ν A (bandProfile z (x / b)) (strain u v x y))
    (hload : (S 0 0).xx ≠ 0) :
    ∃ x ∈ Ioo (-L) L, ∃ y ∈ Ioo (-H) H, (S x y).xx ≠ (S x 0).xx := by
  by_contra! hax
  exact free_side_embedding_obstruction M hL hH hν hν0 hload hA hb hz h
    (fun x hx y hy => (hs x hx y hy).symm.trans (hfree.uniaxial hL hH hax x hx y hy))

end LeanPF.PlaneStress
