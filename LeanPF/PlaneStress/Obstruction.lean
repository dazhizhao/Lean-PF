module

public import LeanPF.PlaneStress.FreeBoundary

/-! Rigidity of an active Rankine profile beside a traction-free side. Only
the central part of the band is needed. The argument makes no restriction
on the traction at the ends of the specimen or on its section resultants. -/

@[expose] public section
namespace LeanPF.PlaneStress
open LeanPF.Wu Real Set

variable {L H b A ν z T : ℝ} {u v : Field2} {S : ℝ → ℝ → Sym2}

theorem active_determinant (M : Material) (hν : Valid ν) (hA : 0 < A) (hb : 0 < b)
    (hz : z ∈ Ioo (0 : ℝ) 1) {x y : ℝ} (hx : |x| < b * π / 2)
    (ha : M.G / (π * b) * (deriv α (D b z x) - 2 * b ^ 2 * deriv (deriv (D b z)) x) =
      rankine M ν A (D b z x) (strain u v x y)) :
    let s := stress M ν A (D b z x) (strain u v x y)
    let F := strength M b A * z
    (F - s.xx) * (F - s.yy) = s.xy^2 := by
  intro s F
  have ht : 0 < F := mul_pos (strength_pos M hb hA) hz.1
  have h := ha.symm.trans (D_active M hb hA hz
    (strip_drive M b 0 hν hA hz ht.le) x y hx)
  rw [driving, strip_strain M ν b 0 _ hA hz] at h
  let w := omega A (D b z x)
  let R := effective M ν (strain u v x y)
  have he : w * max (major R) 0 = F := rankine_stress_level M hν hA (D_range b hz x) ht.le h
  have hm : 0 < major R := by
    by_contra! hn
    rw [max_eq_right hn,mul_zero] at he
    exact ht.ne he
  rw [max_eq_left hm.le] at he
  have hc : (major R - R.xx)*(major R - R.yy) - R.xy^2 = 0 := (principal_max R).1
  change (F-w*R.xx)*(F-w*R.yy) = (w*R.xy)^2
  rw [← he,← mul_sub,← mul_sub,mul_mul_mul_comm,mul_pow,sub_eq_zero.mp hc,pow_two w]

private theorem translated_obstruction (M : Material) (hH : 0 < H)
    (hν : Valid ν) (hν0 : ν ≠ 0) (hT : T ≠ 0) (hA : 0 < A) (hb : 0 < b)
    (hz : z ∈ Ioo (0 : ℝ) 1) (h : SliceDifferentiable L H u v)
    {r : ℝ} (hr : 0 < r) (hrL : r ≤ L) (hrH : r ≤ H)
    (hs : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (H - r) H,
      stress M ν A (D b z x) (strain u v x y) = ⟨T, 0, 0⟩) : False := by
  let c := H-r/2
  let f : Field2 := fun x y => u x (y+c)
  let g : Field2 := fun x y => v x (y+c)
  have h1 (x : ℝ) (hx : x ∈ Ioo (-r) r) : x ∈ Ioo (-L) L :=
    ⟨(neg_le_neg hrL).trans_lt hx.1,hx.2.trans_le hrL⟩
  have h2 (y : ℝ) (hy : y ∈ Ioo (-(r/2)) (r/2)) : y+c ∈ Ioo (H - r) H := by
    unfold c
    constructor <;> linarith [hy.1,hy.2]
  have h3 (y : ℝ) (hy : y ∈ Ioo (-(r/2)) (r/2)) : y+c ∈ Ioo (-H) H :=
    ⟨by linarith [(h2 y hy).1],(h2 y hy).2⟩
  apply free_side_embedding_obstruction (u := f) (v := g) M hr (half_pos hr) hν hν0 hT hA hb hz
  · intro x hx y hy
    obtain ⟨ux,uy,vx,vy⟩ := h x (h1 x hx) _ (h3 y hy)
    exact ⟨ux,uy.comp y ((hasDerivAt_id' y).add_const c).differentiableAt,vx,
      vy.comp y ((hasDerivAt_id' y).add_const c).differentiableAt⟩
  intro x hx y hy
  obtain ⟨_,uy,_,vy⟩ := h x (h1 x hx) _ (h3 y hy)
  have d (a : ℝ → ℝ) (ha : DifferentiableAt ℝ a (y+c)) :
      deriv (fun s => a (s+c)) y = deriv a (y+c) := by
    simpa only [Function.comp_def,mul_one] using
      (ha.hasDerivAt.comp y ((hasDerivAt_id' y).add_const c)).deriv
  have e : strain f g x y = strain u v x (y+c) := by
    unfold strain f g
    rw [d _ uy,d _ vy]
  rw [e]
  exact hs x hx _ (h2 y hy)

/-- The central portion of the original 1D damage band cannot stay active
across the height of a free strip for any regular stress field of the stated
class. The only joint continuity imposed is at the middle of the upper face. -/
theorem free_profile_impossible (M : Material) (hL : 0 < L) (hH : 0 < H)
    (hν : Valid ν) (hν0 : ν ≠ 0) (hA : 0 < A) (hb : 0 < b)
    (hz : z ∈ Ioo (0 : ℝ) 1) (h : SliceDifferentiable L H u v)
    (hfree : FreeSideEquilibrium L H S)
    (hs : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      S x y = stress M ν A (D b z x) (strain u v x y))
    (ha : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H, |x| < b * π / 2 →
      M.G / (π * b) * (deriv α (D b z x) - 2 * b ^ 2 * deriv (deriv (D b z)) x) =
        rankine M ν A (D b z x) (strain u v x y))
    (hc : ContinuousWithinAt (fun p : ℝ × ℝ => (S p.1 p.2).yy)
      (Ioo (-L) L ×ˢ Ioc (-H) H) (0, H))
    (htx : ∀ x ∈ Ioo (-L) L, ContinuousOn (fun y => deriv (fun t => (S t y).xy) x) (Ioc (-H) H))
    (hyx : ∀ x ∈ Ioo (-L) L, ContinuousOn (fun y => deriv (fun t => (S t y).yy) x) (Ioc (-H) H))
    (hdy : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H, DifferentiableAt ℝ (fun t => (S t y).yy) x) :
    False := by
  let F := strength M b A * z
  have hf : 0 < F := mul_pos (strength_pos M hb hA) hz.1
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp hc F hf
  let r := min (min L H) (min δ (b*π/2))
  have hr : 0 < r := by unfold r; positivity
  have rl : r ≤ L := (min_le_left _ _).trans (min_le_left _ _)
  have rh : r ≤ H := (min_le_left _ _).trans (min_le_right _ _)
  have rd : r ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have rb : r ≤ b*π/2 := (min_le_right _ _).trans (min_le_right _ _)
  have lo : -H ≤ H-r := by linarith
  have xx : Ioo (-r) r ⊆ Ioo (-L) L := Ioo_subset_Ioo (neg_le_neg rl) rl
  have yy : Ioo (H - r) H ⊆ Ioo (-H) H := Ioo_subset_Ioo lo le_rfl
  have ff : FreeSideEquilibrium r H S :=
    ⟨fun x hx => hfree.divX x (xx hx),fun x hx => hfree.divY x (xx hx),
     fun x hx => hfree.shear x (xx hx),fun x hx => hfree.normal x (xx hx),
     fun x hx => hfree.bottom x (xx hx),fun x hx => hfree.top x (xx hx)⟩
  have det (x : ℝ) (hx : x ∈ Ioo (-r) r) (y : ℝ) (hy : y ∈ Ioo (H - r) H) :
      (F-(S x y).xx)*(F-(S x y).yy) = (S x y).xy^2 := by
    have fit := (abs_lt.mpr hx).trans_le rb
    rw [hs x (xx hx) y (yy hy)]
    exact active_determinant M hν hA hb hz fit (ha x (xx hx) y (yy hy) fit)
  have pos (x : ℝ) (hx : x ∈ Ioo (-r) r) (y : ℝ) (hy : y ∈ Ioo (H - r) H) :
      0 < F-(S x y).yy := by
    have ht : dist (x,y) ((0,H) : ℝ × ℝ) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      simp only [sub_zero]
      exact ⟨(abs_lt.mpr hx).trans_le rd, abs_lt.mpr
        ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have hclose := hnear (x := (x,y)) ⟨xx hx,Ioo_subset_Ioc_self (yy hy)⟩ ht
    change dist (S x y).yy (S 0 H).yy < F at hclose
    rw [(hfree.top 0 ⟨neg_lt_zero.mpr hL,hL⟩).2,Real.dist_eq,sub_zero] at hclose
    exact sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) hclose)
  have sub : Ioc (H - r) H ⊆ Ioc (-H) H := Ioc_subset_Ioc lo le_rfl
  have eq := free_boundary_propagation ff hf lo (sub_lt_self H hr) det pos
    (fun x hx => (htx x (xx hx)).mono sub) (fun x hx => (hyx x (xx hx)).mono sub)
    (fun x hx y hy => hdy x (xx hx) y (yy hy))
  apply translated_obstruction M hH hν hν0 hf.ne' hA hb hz h hr rl rh
  exact fun x hx y hy => (hs x (xx hx) y (yy hy)).symm.trans (eq x hx y hy)

end LeanPF.PlaneStress
