module

public import LeanPF.PlaneStress.FreeRankine
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Propagation from the traction-free top edge

Differentiating the characteristic determinant in x turns the first
balance into a homogeneous linear ODE along each vertical segment.
The free bottom edge is not used.
-/

@[expose] public section
namespace LeanPF.PlaneStress
open Real Set LeanPF.Wu Filter MeasureTheory
open scoped Topology

private theorem linear_zero {f g : ℝ → ℝ} {a d : ℝ} (had : a < d)
    (hf : ContinuousOn f (Icc a d)) (hg : ContinuousOn g (Icc a d)) (h0 : f d = 0)
    (he : ∀ t ∈ Ioo a d, HasDerivAt f (f t * g t) t) : f a = 0 := by
  let P := fun t => ∫ y in a..t, g y
  have hi := hg.intervalIntegrable_of_Icc (μ := volume) had.le
  have hc : ContinuousOn P (Icc a d) := by
    rw [← uIcc_of_le had.le]
    exact intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hp (t) (ht : t ∈ Ioo a d) : HasDerivAt P (g t) t := by
    have h := hg.mono Ioo_subset_Icc_self
    exact intervalIntegral.integral_hasDerivAt_right
      ((hg.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      (h.stronglyMeasurableAtFilter isOpen_Ioo _ ht)
      (h.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hh := uniform_stress (σ := fun t => f t * exp (-P t)) had
    (hf.mul (Real.continuous_exp.comp_continuousOn hc.neg)) (fun t ht => by
      convert! (he t ht).mul (hp t ht).neg.exp using 1
      ring)
  simpa [h0, P] using hh.symm

theorem free_boundary_propagation {L H T y₀ : ℝ} {S : ℝ → ℝ → Sym2}
    (hfree : FreeSideEquilibrium L H S) (hT : 0 < T) (hlo : -H ≤ y₀) (_hhi : y₀ < H)
    (hdet : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo y₀ H,
      (T - (S x y).xx) * (T - (S x y).yy) = (S x y).xy ^ 2)
    (hp : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo y₀ H, 0 < T - (S x y).yy)
    (htx : ∀ x ∈ Ioo (-L) L, ContinuousOn (fun y => deriv (fun t => (S t y).xy) x) (Ioc y₀ H))
    (hyx : ∀ x ∈ Ioo (-L) L, ContinuousOn (fun y => deriv (fun t => (S t y).yy) x) (Ioc y₀ H))
    (hdy : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo y₀ H, DifferentiableAt ℝ (fun t => (S t y).yy) x) :
    ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo y₀ H, S x y = ⟨T, 0, 0⟩ := by
  have sub : Ioo y₀ H ⊆ Ioo (-H) H := Ioo_subset_Ioo hlo le_rfl
  have closed : Ioc y₀ H ⊆ Icc (-H) H :=
    fun _ h => ⟨hlo.trans h.1.le,h.2⟩
  have shear (x) (hx : x ∈ Ioo (-L) L) (y) (hy : y ∈ Ioo y₀ H) : (S x y).xy = 0 := by
    let p := fun t => T - (S x t).yy
    let w := fun t => (S x t).xy
    let g := fun t => (2 * deriv (fun s => (S s t).xy) x * p t +
      w t * deriv (fun s => (S s t).yy) x) / (p t) ^ 2
    have hpp (t) (ht : t ∈ Ioc y₀ H) : 0 < p t := by
      rcases ht.2.eq_or_lt with rfl | hlt
      · simpa [p,(hfree.top x hx).2] using hT
      exact hp x hx t ⟨ht.1,hlt⟩
    have hpc : ContinuousOn p (Ioc y₀ H) :=
      continuousOn_const.sub ((hfree.normal x hx).mono closed)
    have hw : ContinuousOn w (Ioc y₀ H) := (hfree.shear x hx).mono closed
    have hg : ContinuousOn g (Ioc y₀ H) :=
      (((continuousOn_const.mul (htx x hx)).mul hpc).add ((hw.mul (hyx x hx)))).div
        (hpc.pow 2) (fun t ht => (sq_pos_of_pos (hpp t ht)).ne')
    have hsub : Icc y H ⊆ Ioc y₀ H := fun _ h => ⟨hy.1.trans_le h.1,h.2⟩
    refine linear_zero hy.2 (hw.mono hsub) (hg.mono hsub) (hfree.top x hx).1 ?_
    intro t ht
    have hti : t ∈ Ioo y₀ H := ⟨hy.1.trans ht.1,ht.2⟩
    obtain ⟨a,ha,hw'⟩ := hfree.divX x hx t (sub hti)
    obtain ⟨c,hc,_⟩ := hfree.divY x hx t (sub hti)
    have hd := (hdy x hx t hti).hasDerivAt
    have hi : (fun r => (T - (S r t).xx) * (T - (S r t).yy)) =ᶠ[𝓝 x]
        fun r => (S r t).xy ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with r hr using hdet r hr t hti
    have hh := ((ha.const_sub T).mul (hd.const_sub T)).unique
      ((hc.pow 2).congr_of_eventuallyEq hi)
    norm_num at hh
    apply hw'.congr_deriv
    dsimp only [g,w,p]
    rw [hc.deriv, ← mul_div_assoc, eq_div_iff (sq_pos_of_pos (hp x hx t hti)).ne']
    linarith only [congrArg (fun r => r * (T - (S x t).yy)) hh,
      congrArg (fun r => r * deriv (fun s => (S s t).yy) x) (hdet x hx t hti)]
  intro x hx y hy
  have hyy : (S x y).yy = 0 := by
    have hh := (hfree.normal x hx).mono
      (Icc_subset_Icc (hlo.trans hy.1.le) (le_refl H))
    refine (uniform_stress hy.2 hh ?_).symm.trans (hfree.top x hx).2
    intro t ht
    have hti : t ∈ Ioo y₀ H := ⟨hy.1.trans ht.1,ht.2⟩
    obtain ⟨c,hc,hn⟩ := hfree.divY x hx t (sub hti)
    have he : (fun r => (S r t).xy) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with r hr using shear r hr t hti
    have h0 := hc.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he)
    simpa only [h0,neg_zero] using hn
  have hd := hdet x hx y hy
  rw [shear x hx y hy, zero_pow (by decide : 2 ≠ 0)] at hd
  have hxx := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (hp x hx y hy).ne')
  change (⟨(S x y).xx, (S x y).yy, (S x y).xy⟩ : Sym2) = _
  rw [← hxx, hyy, shear x hx y hy]

end LeanPF.PlaneStress
