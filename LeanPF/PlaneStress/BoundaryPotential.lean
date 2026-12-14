module

public import LeanPF.PlaneStress.FreeRankine
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Uniform boundary strip and the integrated stress deficit

Only vertical traces of the three stresses are needed. Horizontal continuity
of the two entries in the deficit estimate follows from the balance laws.
Joint regularity of the axial derivative is used later in the potential.
-/

@[expose] public section
namespace LeanPF.PlaneStress
open Set Filter Real MeasureTheory
open scoped Topology

variable {L H T a b s K : ℝ} {S : ℝ → ℝ → Sym2} {p : Field2}

noncomputable def boundaryPotential (S : ℝ → ℝ → Sym2) (T H x t : ℝ) :=
  ∫ y in H - t..H, T - (S x y).xx

structure PotentialStrip (S : ℝ → ℝ → Sym2) (T H a b s K : ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry (boundaryPotential S T H)) (Icc a b ×ˢ Icc 0 s)
  normal : ContinuousOn (fun p : ℝ × ℝ => T - (S p.1 (H - p.2)).xx) (Icc a b ×ˢ Icc 0 s)
  base : ∀ x ∈ Icc a b, boundaryPotential S T H x 0 = 0
  nonneg : ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 s, 0 ≤ boundaryPotential S T H x t
  dx : ∀ x ∈ Icc a b, ∀ t ∈ Ioc 0 s,
    HasDerivAt (fun u => boundaryPotential S T H u t) (-(S x (H - t)).xy) x
  dt : ∀ x ∈ Icc a b, ∀ t ∈ Ioc 0 s,
    HasDerivAt (boundaryPotential S T H x) (T - (S x (H - t)).xx) t
  bound : ∀ x ∈ Icc a b, ∀ t ∈ Ioc 0 s, T - (S x (H - t)).xx ≤ K * |-(S x (H - t)).xy|

private theorem inside_depth (hH : 0 < H) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) H) :
    H - t ∈ Ioo (-H) H := ⟨by linarith [ht.2],sub_lt_self _ ht.1⟩

/-- On a single vertical line both the lower bound for the transverse gap
and a shear cap follow from the top traces. The radius can depend on x. -/
private theorem vertical_cap (hH : 0 < H) (hT : 0 < T)
    (hfree : FreeSideEquilibrium L H S)
    (hn : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H, 0 ≤ T - (S x y).xx)
    (he : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      (T - (S x y).xx) * (T - (S x y).yy) = (S x y).xy ^ 2)
    (x : ℝ) (hx : x ∈ Ioo (-L) L) :
    ∃ δ > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) H, t < δ →
      T - (S x (H - t)).xx ≤ 2 / T * (S x (H - t)).xy ^ 2 ∧ |(S x (H - t)).xy| ≤ 1 := by
  have ht : H ∈ Icc (-H) H := right_mem_Icc.mpr (neg_lt_self hH).le
  obtain ⟨δ,hδ,hp⟩ := Metric.continuousWithinAt_iff.mp (hfree.normal x hx H ht) _ (half_pos hT)
  obtain ⟨r,hr,hτ⟩ := Metric.continuousWithinAt_iff.mp (hfree.shear x hx H ht) _ zero_lt_one
  refine ⟨min δ r,lt_min hδ hr,?_⟩
  intro t ht' h
  have hy := inside_depth hH ht'
  have hdist : dist (H - t) H = t := by rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,
    abs_neg,abs_of_pos ht'.1]
  have hp' := hp (Ioo_subset_Icc_self hy) (hdist.trans_lt (lt_min_iff.mp h).1)
  have hτ' := hτ (Ioo_subset_Icc_self hy) (hdist.trans_lt (lt_min_iff.mp h).2)
  rw [Real.dist_eq,(hfree.top x hx).2,sub_zero] at hp'
  rw [Real.dist_eq,(hfree.top x hx).1,sub_zero] at hτ'
  refine ⟨?_,hτ'.le⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hT,← he x hx _ hy]
  have hb : T ≤ 2 * (T - (S x (H - t)).yy) :=
    by linarith only [(le_abs_self _).trans hp'.le]
  linarith only [mul_le_mul_of_nonneg_left hb (hn x hx _ hy)]

/-- Baire is applied to the open horizontal interval. Each closed set is
defined only by the axial and shear stresses, never by horizontal continuity
of the transverse stress. -/
theorem uniform_boundary_strip (hL : 0 < L) (hH : 0 < H) (hT : 0 < T)
    (hfree : FreeSideEquilibrium L H S)
    (hn : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H, 0 ≤ T - (S x y).xx)
    (he : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      (T - (S x y).xx) * (T - (S x y).yy) = (S x y).xy ^ 2) :
    ∃ a b s : ℝ, -L < a ∧ a < b ∧ b < L ∧ 0 < s ∧ s < H ∧
      ∀ x ∈ Icc a b, ∀ t ∈ Ioc 0 s,
        T - (S x (H - t)).xx ≤ 2 / T * (S x (H - t)).xy ^ 2 ∧
        |(S x (H - t)).xy| ≤ 1 := by
  let I := Ioo (-L) L
  have hi : IsOpen I := isOpen_Ioo
  let _ : Nonempty I := ⟨⟨0,neg_lt_zero.mpr hL,hL⟩⟩
  let _ : BaireSpace I := hi.baireSpace
  let w (n : ℕ) := H / ((n : ℝ) + 2)
  have hw (n : ℕ) : w n ∈ Ioo (0 : ℝ) H := by
    unfold w
    exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by
      nlinarith [Nat.cast_nonneg (α := ℝ) n])⟩
  let E (n : ℕ) : Set I := ⋂ t ∈ Ioc 0 (w n),
    {x | T - (S x (H - t)).xx ≤ 2 / T * (S x (H - t)).xy ^ 2} ∩
      {x | |(S x (H - t)).xy| ≤ 1}
  have hc (n : ℕ) : IsClosed (E n) := by
    apply isClosed_biInter
    intro t ht
    have hy := inside_depth hH ⟨ht.1, ht.2.trans_lt (hw n).2⟩
    have hx : ContinuousOn (fun x => (S x (H - t)).xx) I := by
      intro x h
      obtain ⟨_,hd,_⟩ := hfree.divX x h _ hy
      exact hd.continuousAt.continuousWithinAt
    have hτ : ContinuousOn (fun x => (S x (H - t)).xy) I := by
      intro x h
      obtain ⟨_,hd,_⟩ := hfree.divY x h _ hy
      exact hd.continuousAt.continuousWithinAt
    exact (isClosed_le (continuous_const.sub hx.domRestrict)
      (continuous_const.mul (hτ.domRestrict.pow 2))).inter
      (isClosed_le hτ.domRestrict.abs continuous_const)
  have hu : (⋃ n, E n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨δ,hδ,h⟩ := vertical_cap hH hT hfree hn he x x.property
    obtain ⟨n,hn⟩ := exists_nat_gt (H / δ)
    have hl : w n < δ := (div_lt_iff₀ (by positivity)).mpr
      (by nlinarith [(div_lt_iff₀ hδ).mp hn])
    exact mem_iUnion.mpr ⟨n,mem_iInter₂.mpr fun t ht =>
      h t ⟨ht.1,ht.2.trans_lt (hw n).2⟩ (ht.2.trans_lt hl)⟩
  obtain ⟨n,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  have ho := hi.isOpenMap_subtype_val _ (isOpen_interior (s := E n))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (mem_image_of_mem _ hx))
  let b := (x : ℝ) + δ / 2
  have he' (t : ℝ) (ht : t ∈ Icc (x : ℝ) b) :
      t ∈ Subtype.val '' interior (E n) := by
    apply hδ'
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    unfold b at ht
    linarith [ht.2]
  have hxb : x.val < b := lt_add_of_pos_right _ (half_pos hδ)
  have hb : b < L := by
    obtain ⟨z,_,ez⟩ := he' _ (right_mem_Icc.mpr hxb.le)
    exact ez ▸ z.property.2
  refine ⟨_,_,_,x.property.1,hxb,hb,(hw n).1,(hw n).2,?_⟩
  intro y hy t ht
  obtain ⟨z,hz,rfl⟩ := he' _ hy
  exact mem_iInter₂.mp (interior_subset hz) t ht

/-- Horizontal integration of the supplied derivative. The vertical traces
suffice to extend the identity to both endpoints. -/
private theorem horizontal_increment (hL : 0 < L) (hH : 0 < H)
    (hc : ∀ x ∈ Ioo (-L) L, ContinuousOn (fun y => (S x y).xx) (Icc (-H) H))
    (hp : Continuous (Function.uncurry p))
    (hd : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      HasDerivAt (fun t => (S t y).xx) (p x y) x)
    {x y : ℝ} (hx : x ∈ Ioo (-L) L) (hy : y ∈ Icc (-H) H) :
    (∫ u in (0 : ℝ)..x, p u y) = (S x y).xx - (S 0 y).xx := by
  have h0 : (0 : ℝ) ∈ Ioo (-L) L := ⟨neg_lt_zero.mpr hL,hL⟩
  have h (y : ℝ) (hy' : y ∈ Ioo (-H) H) :
      (∫ u in (0 : ℝ)..x, p u y) = (S x y).xx - (S 0 y).xx := by
    have hi : Continuous (fun u => p u y) := hp.comp (continuous_id.prodMk continuous_const)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hd u (ordConnected_Ioo.uIcc_subset h0 hx hu) y hy')
      (hi.intervalIntegrable _ _)
  have h₁ : ContinuousOn (fun y => ∫ u in (0 : ℝ)..x, p u y) (closure (Ioo (-H) H)) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y u => p u y) (hp.comp continuous_swap) 0 x).continuousOn
  have h₂ : ContinuousOn (fun y => (S x y).xx - (S 0 y).xx) (closure (Ioo (-H) H)) := by
    rw [closure_Ioo (neg_lt_self hH).ne]
    exact (hc x hx).sub (hc 0 h0)
  rw [← closure_Ioo (neg_lt_self hH).ne] at hy
  exact le_antisymm (le_on_closure (fun y h' => (h y h').le) h₁ h₂ hy)
    (le_on_closure (fun y h' => (h y h').ge) h₂ h₁ hy)

/-- A continuous extension of the deficit for use with parameter integrals.
Only the central vertical slice is extended, by constant continuation. -/
private theorem deficit_extension (hL : 0 < L) (hH : 0 < H) (T : ℝ)
    (hc : ∀ x ∈ Ioo (-L) L, ContinuousOn (fun y => (S x y).xx) (Icc (-H) H))
    (hp : Continuous (Function.uncurry p))
    (hd : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      HasDerivAt (fun t => (S t y).xx) (p x y) x) :
    ∃ F : Field2, Continuous (Function.uncurry F) ∧
      ∀ x ∈ Ioo (-L) L, ∀ y ∈ Icc (-H) H, F x y = T - (S x y).xx := by
  let g (y : ℝ) := max (-H) (min H y)
  have hg : Continuous (fun y => (S 0 (g y)).xx) :=
    (hc 0 ⟨neg_lt_zero.mpr hL,hL⟩).comp_continuous
      (show Continuous g by unfold g; fun_prop)
      (fun y => ⟨le_max_left _ _,max_le (neg_lt_self hH).le (min_le_left _ _)⟩)
  have hi : Continuous (fun z : ℝ × ℝ => ∫ u in (0 : ℝ)..z.1, p u z.2) :=
    (intervalIntegral.continuous_parametric_primitive_of_continuous
      (a₀ := 0) (μ := volume) (f := fun y u => p u y) (hp.comp continuous_swap)).comp
      continuous_swap
  refine ⟨fun x y => T - (S 0 (g y)).xx - ∫ u in (0 : ℝ)..x, p u y,
    (continuous_const.sub (hg.comp continuous_snd)).sub hi,?_⟩
  intro x hx y hy
  dsimp only
  rw [horizontal_increment hL hH hc hp hd hx hy,
    show g y = y by unfold g; rw [min_eq_right hy.2,max_eq_right hy.1]]
  ring

private theorem depth_range (hH : 0 < H) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    H - t ∈ Icc (-H) H := ⟨by linarith [ht.2],sub_le_self _ ht.1⟩

private theorem depth_substitution {x t : ℝ} (hx : x ∈ Ioo (-L) L)
    (hH : 0 < H) (ht : t ∈ Icc (0 : ℝ) H) {F : Field2}
    (he : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Icc (-H) H, F x y = T - (S x y).xx) :
    boundaryPotential S T H x t = ∫ r in (0 : ℝ)..t, F x (H - r) := by
  rw [intervalIntegral.integral_comp_sub_left (F x) H,sub_zero]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (sub_le_self _ ht.1)]
  exact fun y hy => (he x hx y ⟨(depth_range hH ht).1.trans hy.1,hy.2⟩).symm

/-- Shear is the vertical primitive of the axial stress derivative with
the free top edge as its zero trace. -/
private theorem shear_integral (hH : 0 < H) (hfree : FreeSideEquilibrium L H S)
    (hp : Continuous (Function.uncurry p))
    (hd : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      HasDerivAt (fun t => (S t y).xx) (p x y) x)
    {x t : ℝ} (hx : x ∈ Ioo (-L) L) (ht : t ∈ Ioo (0 : ℝ) H) :
    (∫ y in H - t..H, p x y) = (S x (H - t)).xy := by
  have hy := inside_depth hH ht
  have hxy : Continuous (p x) := hp.comp (continuous_const.prodMk continuous_id)
  have hder (y : ℝ) (h : y ∈ Ioo (H - t) H) :
      HasDerivAt (fun r => (S x r).xy) (-p x y) y := by
    have hh : y ∈ Ioo (-H) H := ⟨hy.1.trans h.1,h.2⟩
    obtain ⟨q,hq,hs⟩ := hfree.divX x hx y hh
    rwa [← hq.unique (hd x hx y hh)]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.2.le
    ((hfree.shear x hx).mono (Icc_subset_Icc_left hy.1.le)) hder
    (hxy.neg.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_neg,(hfree.top x hx).1,zero_sub,
    neg_inj] at he
  exact he

/-- Differentiate the true interval integral by Fubini on a rectangle.
The opposite orientation in the horizontal difference gives the minus sign. -/
theorem boundaryPotential_dx (hL : 0 < L) (hH : 0 < H) (T : ℝ)
    (hfree : FreeSideEquilibrium L H S)
    (hc : ∀ x ∈ Ioo (-L) L, ContinuousOn (fun y => (S x y).xx) (Icc (-H) H))
    (hp : Continuous (Function.uncurry p))
    (hd : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      HasDerivAt (fun t => (S t y).xx) (p x y) x)
    {x t : ℝ} (hx : x ∈ Ioo (-L) L) (ht : t ∈ Ioo (0 : ℝ) H) :
    HasDerivAt (fun u => boundaryPotential S T H u t) (-(S x (H - t)).xy) x := by
  let g (u : ℝ) := ∫ y in H - t..H, p u y
  have hg : Continuous g :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hp _ _
  have hprim := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  rw [← shear_integral hH hfree hp hd hx ht]
  apply (hprim.const_sub (boundaryPotential S T H 0 t)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
  have hy := inside_depth hH ht
  have hint : IntegrableOn (Function.uncurry p) (uIoc 0 u ×ˢ uIoc (H - t) H) :=
    (hp.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hi : IntervalIntegrable (fun y => T - (S 0 y).xx) volume (H - t) H :=
    (continuousOn_const.sub ((hc 0 ⟨neg_lt_zero.mpr hL,hL⟩).mono
      (Icc_subset_Icc_left hy.1.le))).intervalIntegrable_of_Icc hy.2.le
  have hj : Continuous (fun y => ∫ r in (0 : ℝ)..u, p r y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y r => p r y) (hp.comp continuous_swap) 0 u
  change boundaryPotential S T H u t = boundaryPotential S T H 0 t -
    ∫ r in (0 : ℝ)..u, ∫ y in H - t..H, p r y
  rw [boundaryPotential,boundaryPotential,intervalIntegral_intervalIntegral_swap hint,
    ← intervalIntegral.integral_sub hi (hj.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hy.2.le]
  intro y hy'
  dsimp only
  rw [horizontal_increment hL hH hc hp hd hu ⟨hy.1.le.trans hy'.1,hy'.2⟩]
  ring

/-- The true primitive of the axial deficit on a nondegenerate top strip.
The linear estimate uses the extra shear cap built into the same Baire
argument as the quadratic estimate. No transverse horizontal derivative
and no joint continuity of the transverse stress are required. -/
theorem boundary_potential_strip (hL : 0 < L) (hH : 0 < H) (hT : 0 < T)
    (hfree : FreeSideEquilibrium L H S)
    (hc : ∀ x ∈ Ioo (-L) L, ContinuousOn (fun y => (S x y).xx) (Icc (-H) H))
    (hp : Continuous (Function.uncurry p))
    (hd : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      HasDerivAt (fun t => (S t y).xx) (p x y) x)
    (hn : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H, 0 ≤ T - (S x y).xx)
    (he : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      (T - (S x y).xx) * (T - (S x y).yy) = (S x y).xy ^ 2) :
    ∃ a b s K : ℝ, -L < a ∧ a < b ∧ b < L ∧ 0 < s ∧ s < H ∧ 0 < K ∧
      PotentialStrip S T H a b s K := by
  obtain ⟨a,b,s,ha,hab,hb,hs,hsH,hcap⟩ := uniform_boundary_strip hL hH hT hfree hn he
  obtain ⟨F,hF,hrep⟩ := deficit_extension hL hH T hc hp hd
  have hi (x : ℝ) (hx : x ∈ Icc a b) : x ∈ Ioo (-L) L :=
    ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  have hj (t : ℝ) (ht : t ∈ Icc (0 : ℝ) s) : t ∈ Icc (0 : ℝ) H := ⟨ht.1,ht.2.trans hsH.le⟩
  let g (x t : ℝ) := F x (H - t)
  have hg : Continuous (Function.uncurry g) :=
    hF.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))
  have hK := div_pos zero_lt_two hT
  refine ⟨a,b,s,2 / T,ha,hab,hb,hs,hsH,hK,?_⟩
  constructor
  · have hp' := intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ := volume) (a₀ := 0) hg
    apply hp'.continuousOn.congr
    exact fun z hz => depth_substitution (hi z.1 hz.1) hH (hj z.2 hz.2) hrep
  · apply hg.continuousOn.congr
    exact fun z hz => (hrep z.1 (hi z.1 hz.1) _ (depth_range hH (hj z.2 hz.2))).symm
  · intro x _
    simp [boundaryPotential]
  · intro x hx t ht
    apply intervalIntegral.integral_nonneg (sub_le_self _ ht.1)
    intro y hy
    have hyy : y ∈ closure (Ioo (-H) H) := by
      rw [closure_Ioo (neg_lt_self hH).ne]
      exact ⟨(depth_range hH (hj t ht)).1.trans hy.1,hy.2⟩
    apply le_on_closure (f := fun _ => 0) (g := fun y => T - (S x y).xx)
      (hn x (hi x hx)) continuousOn_const _ hyy
    rw [closure_Ioo (neg_lt_self hH).ne]
    exact continuousOn_const.sub (hc x (hi x hx))
  · intro x hx t ht
    exact boundaryPotential_dx hL hH T hfree hc hp hd (hi x hx) ⟨ht.1,ht.2.trans_lt hsH⟩
  · intro x hx t ht
    have ht' : t ∈ Ioo (0 : ℝ) H := ⟨ht.1,ht.2.trans_lt hsH⟩
    have hg' : Continuous (g x) := hg.comp (continuous_const.prodMk continuous_id)
    have hh := intervalIntegral.integral_hasDerivAt_right (hg'.intervalIntegrable 0 t)
      hg'.aestronglyMeasurable.stronglyMeasurableAtFilter hg'.continuousAt
    rw [← hrep x (hi x hx) _ (Ioo_subset_Icc_self (inside_depth hH ht'))]
    apply hh.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht'] with t ht
    exact depth_substitution (hi x hx) hH (Ioo_subset_Icc_self ht) hrep
  · intro x hx t ht
    obtain ⟨h,h'⟩ := hcap x hx t ht
    rw [abs_neg]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    rw [← sq_abs]
    exact pow_le_of_le_one (abs_nonneg _) h' (by decide)

end LeanPF.PlaneStress
