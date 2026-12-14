module

public import LeanPF.Wu2018.Profile
public import LeanPF.Wu2018.Model
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Planar damage balance of the centered band

The physical coordinate is x, and z is the traction divided by the strength.
All tests may depend on both coordinates. The two fronts transmit zero flux.
The second derivative is used only in the open active and inactive regions.
-/

@[expose] public section
namespace LeanPF.PlaneStress

open LeanPF.Wu Real Set MeasureTheory Filter
open scoped Topology

/-- Physical damage along the bar. The lift is constant in y. -/
noncomputable def D (b z x : ℝ) := bandProfile z (x / b)

/-- Classical planar variations. No trace condition is imposed at the exterior
boundary or at either tip of the band. -/
structure DamageTest (η : ℝ → ℝ → ℝ) : Prop where
  value : Continuous (Function.uncurry η)
  dx : Continuous (fun p : ℝ × ℝ => deriv (fun t => η t p.2) p.1)
  dy : Continuous (fun p : ℝ × ℝ => deriv (η p.1) p.2)
  diffX : ∀ y, Differentiable ℝ (fun t => η t y)
  diffY : ∀ x, Differentiable ℝ (η x)

/-- Internal residual for an x-dependent damage field tested against η(x,y).
The vertical contribution is kept in the formula before simplification. -/
noncomputable def damageIntegrand (M : Material) (b : ℝ) (d : ℝ → ℝ)
    (drive η : ℝ → ℝ → ℝ) (x y : ℝ) :=
  (M.G / (π * b) * deriv α (d x) - drive x y) * η x y +
    2 * b * M.G / π * (deriv d x * deriv (fun t => η t y) x +
      deriv (fun _ : ℝ => d x) y * deriv (η x) y)

noncomputable def damageWeak (M : Material) (b L H : ℝ) (d : ℝ → ℝ)
    (drive η : ℝ → ℝ → ℝ) :=
  ∫ y in -H..H, ∫ x in -L..L, damageIntegrand M b d drive η x y

/-- Mixed strong and weak conditions. At the fronts the matching conditions
replace pointwise use of a second derivative. -/
structure DamageBalance (M : Material) (b L H : ℝ) (d : ℝ → ℝ)
    (drive : ℝ → ℝ → ℝ) : Prop where
  regular : ContDiff ℝ 1 d
  range : ∀ x, d x ∈ Ico (0 : ℝ) 1
  support : ∀ x, 0 < d x ↔ |x| < b * π / 2
  intact : ∀ x, b * π / 2 ≤ |x| → d x = 0 ∧ deriv d x = 0
  normalX : deriv d (-L) = 0 ∧ deriv d L = 0
  normalY : ∀ x y, deriv (fun _ : ℝ => d x) y = 0
  active : ∀ x y, |x| < b * π / 2 →
    M.G / (π * b) * (deriv α (d x) - 2 * b ^ 2 * deriv (deriv d) x) = drive x y
  inactive : ∀ x y, b * π / 2 < |x| →
    drive x y < M.G / (π * b) * (deriv α (d x) - 2 * b ^ 2 * deriv (deriv d) x)
  integrable : ∀ η, DamageTest η →
    (∀ y, IntervalIntegrable (fun x => damageIntegrand M b d drive η x y) volume (-L) L) ∧
    IntervalIntegrable (fun y => ∫ x in -L..L, damageIntegrand M b d drive η x y)
      volume (-H) H
  weak : ∀ η, DamageTest η →
    (∀ x ∈ Icc (-L) L, ∀ y ∈ Icc (-H) H, d x = 0 → 0 ≤ η x y) →
      0 ≤ damageWeak M b L H d drive η
  weak_eq : ∀ η, DamageTest η →
    (∀ x ∈ Icc (-L) L, ∀ y ∈ Icc (-H) H, d x = 0 → η x y = 0) →
      damageWeak M b L H d drive η = 0

variable {b z x L H A : ℝ} {M : Material} {drive η : ℝ → ℝ → ℝ}

/-- Any jointly C¹ function on the plane supplies a test, without a
separability assumption on its two coordinates. -/
theorem DamageTest.of_contDiff (h : ContDiff ℝ 1 (Function.uncurry η)) : DamageTest η := by
  have hd := h.differentiable one_ne_zero
  have hx (x y : ℝ) : HasDerivAt (fun t => η t y)
      (fderiv ℝ (Function.uncurry η) (x,y) (1,0)) x :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry η) (f := fun t => (t,y))
      x (hd (x,y)).hasFDerivAt
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  have hy (x y : ℝ) : HasDerivAt (η x)
      (fderiv ℝ (Function.uncurry η) (x,y) (0,1)) y :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry η) (f := fun t => (x,t))
      y (hd (x,y)).hasFDerivAt
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  refine ⟨h.continuous,?_,?_,fun y x => (hx x y).differentiableAt,
    fun x y => (hy x y).differentiableAt⟩
  · simp_rw [(hx _ _).deriv]
    exact (h.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)
  · simp_rw [(hy _ _).deriv]
    exact (h.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)

theorem D_regular (b : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) : ContDiff ℝ 1 (D b z) :=
  (contDiff_one_iff_deriv.mpr (bandProfile_C1 hz.1 hz.2.le)).comp
    (show ContDiff ℝ 1 (fun x => x / b) by fun_prop)

theorem D_range (b : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    D b z x ∈ Ico (0 : ℝ) 1 := by
  unfold D bandProfile
  split
  · exact ⟨(profile_mem_Icc hz.1.le hz.2.le _).1, profile_lt_one hz.1 hz.2.le _⟩
  · simp

theorem D_center (b : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) : D b z 0 = 1 - z := by
  simp [D,bandProfile,profile_center hz.1.le,pi_div_two_pos.le]

theorem D_support (hb : 0 < b) (hz : z ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    0 < D b z x ↔ |x| < b * π / 2 := by
  rw [D,bandProfile_pos_iff hz.1.le hz.2,abs_div,abs_of_pos hb,div_lt_iff₀ hb]
  ring_nf

private theorem D_slope (b : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    deriv (D b z) x =
      (if |x / b| ≤ π / 2 then deriv (profile z) (x / b) else 0) * (1 / b) :=
  ((bandProfile_hasDerivAt hz.1 hz.2.le (x / b)).comp x
    ((hasDerivAt_id' x).div_const b)).deriv

theorem D_intact (hb : 0 < b) (hz : z ∈ Ioo (0 : ℝ) 1) (hx : b * π / 2 ≤ |x|) :
    D b z x = 0 ∧ deriv (D b z) x = 0 := by
  have h0 := le_antisymm (le_of_not_gt (mt (D_support hb hz x).mp hx.not_gt))
    (D_range b hz x).1
  refine ⟨h0,?_⟩
  rw [D_slope b hz]
  split
  next h =>
    have ht : |x / b| = π / 2 := by
      refine le_antisymm h ?_
      rw [abs_div,abs_of_pos hb,le_div_iff₀ hb]
      linarith
    rw [(profile_tip_data hz.1 hz.2.le ht).2,zero_mul]
  · rw [zero_mul]

/-- The physical first integral extends across both tips and through
the intact exterior. -/
theorem D_first_integral (hb : 0 < b) (hz : z ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    (b * deriv (D b z) x) ^ 2 =
      α (D b z x) * (1 - z ^ 2 / (1 - D b z x) ^ 2) := by
  rw [D_slope b hz,D,bandProfile]
  split
  · rw [show ∀ q : ℝ, b * (q * (1 / b)) = q by intro q; field_simp,
      profile_first_integral hz.1 hz.2.le]
  · simp [alpha_zero]

theorem D_ode (hb : 0 < b) (hz : z ∈ Ioo (0 : ℝ) 1) (hx : |x| < b * π / 2) :
    HasDerivAt (deriv (D b z)) (((1 - D b z x) - z ^ 2 / (1 - D b z x) ^ 3) / b ^ 2) x := by
  have h (x : ℝ) (hh : |x| < b * π / 2) : |x / b| ≤ π / 2 := by
    rw [abs_div,abs_of_pos hb,div_le_iff₀ hb]
    linarith
  have he : D b z x = profile z (x / b) := by rw [D,bandProfile,ite_eq_left (h _ hx)]
  rw [he]
  have hd := ((profile_ode hz.1 hz.2.le (x / b)).comp x
    ((hasDerivAt_id' x).div_const b)).mul_const (1 / b)
  apply (hd.congr_deriv (by ring)).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hx] with t ht
  rw [D_slope b hz,ite_eq_left (h t ht)]
  rfl

private theorem D_flat (hb : 0 < b) (hz : z ∈ Ioo (0 : ℝ) 1) (hx : b * π / 2 < |x|) :
    deriv (deriv (D b z)) x = 0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt continuous_abs.continuousAt hx] with t ht
  exact (D_intact hb hz ht.le).2

private theorem D_driven (M : Material) (hb : 0 < b) (hA : 0 < A) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hdrive : ∀ x y, drive x y =
      (strength M b A * z) ^ 2 / (2 * M.E) * deriv (phi A) (D b z x))
    (x y : ℝ) : drive x y = 2 * M.G / (π * b) * (z ^ 2 / (1 - D b z x) ^ 3) := by
  have hE := M.Epos
  have hπ := pi_pos
  have h := sub_pos.mpr (D_range b hz x).2
  rw [hdrive,mul_pow,strength_sq M hb hA,(phi_hasDerivAt A (D_range b hz x).2).deriv]
  field_simp

theorem D_active (M : Material) (hb : 0 < b) (hA : 0 < A) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hdrive : ∀ x y, drive x y =
      (strength M b A * z) ^ 2 / (2 * M.E) * deriv (phi A) (D b z x))
    (x y : ℝ) (hx : |x| < b * π / 2) :
    M.G / (π * b) * (deriv α (D b z x) - 2 * b ^ 2 * deriv (deriv (D b z)) x) = drive x y := by
  rw [D_driven M hb hA hz hdrive, (D_ode hb hz hx).deriv, (alpha_hasDerivAt _).deriv]
  rw [mul_assoc 2 (b ^ 2),mul_div_cancel₀ _ (sq_pos_of_pos hb).ne']
  ring

theorem D_inactive (M : Material) (hb : 0 < b) (hA : 0 < A) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hdrive : ∀ x y, drive x y =
      (strength M b A * z) ^ 2 / (2 * M.E) * deriv (phi A) (D b z x))
    (x y : ℝ) (hx : b * π / 2 < |x|) :
    drive x y < M.G / (π * b) * (deriv α (D b z x) - 2 * b ^ 2 * deriv (deriv (D b z)) x) := by
  have hg := M.Gpos
  have hπ := pi_pos
  rw [D_driven M hb hA hz hdrive,(D_intact hb hz hx.le).1,D_flat hb hz hx,
    (alpha_hasDerivAt _).deriv]
  field_simp
  nlinarith [hz.1,hz.2]

private theorem planar_continuous (M : Material) (hb : 0 < b) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hdrive : ∀ x y, drive x y =
      (strength M b A * z) ^ 2 / (2 * M.E) * deriv (phi A) (D b z x))
    (hη : DamageTest η) :
    Continuous (Function.uncurry (fun y x => damageIntegrand M b (D b z) drive η x y)) := by
  have hc := (D_regular b hz).continuous
  have hd := (D_regular b hz).continuous_deriv le_rfl
  have ha : Continuous (fun x => deriv α (D b z x)) := by
    simp_rw [(alpha_hasDerivAt _).deriv]
    fun_prop
  have hq : Continuous (fun p : ℝ × ℝ => drive p.2 p.1) := by
    simp_rw [D_driven M hb hA hz hdrive]
    exact continuous_const.mul (continuous_const.div
      ((continuous_const.sub (hc.comp continuous_snd)).pow 3)
      (fun p => pow_ne_zero _ (sub_pos.mpr (D_range b hz p.2).2).ne'))
  simp only [damageIntegrand,deriv_const,zero_mul,add_zero]
  exact (((continuous_const.mul (ha.comp continuous_snd)).sub hq).mul
    (hη.value.comp continuous_swap)).add
      (continuous_const.mul ((hd.comp continuous_snd).mul (hη.dx.comp continuous_swap)))

private theorem inner_continuous (M : Material) (hb : 0 < b) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hdrive : ∀ x y, drive x y =
      (strength M b A * z) ^ 2 / (2 * M.E) * deriv (phi A) (D b z x))
    (hη : DamageTest η) (y : ℝ) :
    Continuous (fun x => damageIntegrand M b (D b z) drive η x y) :=
  (planar_continuous M hb hA hz hdrive hη).comp (continuous_const.prodMk continuous_id)

/-- The active weak equation is an exact boundary flux identity. No second
derivative at either front and no restriction on the traces of η are needed. -/
theorem D_weak_active (M : Material) (hb : 0 < b) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hdrive : ∀ x y, drive x y =
      (strength M b A * z) ^ 2 / (2 * M.E) * deriv (phi A) (D b z x))
    (hη : DamageTest η) (y : ℝ) :
    (∫ x in -(b * π / 2)..b * π / 2, damageIntegrand M b (D b z) drive η x y) = 0 := by
  let r := b * π / 2
  have hr : 0 < r := half_pos (mul_pos hb pi_pos)
  let F (x : ℝ) := 2 * b * M.G / π * (deriv (D b z) x * η x y)
  have hc : Continuous F := continuous_const.mul
    (((D_regular b hz).continuous_deriv le_rfl).mul (hη.diffX y).continuous)
  have he (x : ℝ) (hx : x ∈ Ioo (-r) r) :
      HasDerivAt F (damageIntegrand M b (D b z) drive η x y) x := by
    have hi := abs_lt.mpr hx
    have hd := (D_ode hb hz hi).differentiableAt.hasDerivAt
    apply ((hd.mul ((hη.diffX y x).hasDerivAt)).const_mul (2 * b * M.G / π)).congr_deriv
    rw [damageIntegrand,deriv_const,zero_mul,add_zero,← D_active M hb hA hz hdrive x y hi]
    have hp := pi_pos
    field_simp
    ring
  have hℓ := (D_intact hb hz (show r ≤ |-r| by rw [abs_neg,abs_of_pos hr])).2
  have hᵣ := (D_intact hb hz (show r ≤ |r| from le_abs_self _)).2
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show -r ≤ r by linarith) hc.continuousOn he
    ((inner_continuous M hb hA hz hdrive hη y).intervalIntegrable (-r) r)
  change (∫ x in -r..r, damageIntegrand M b (D b z) drive η x y) = 0
  rw [ht]
  simp [F,hℓ,hᵣ]

/-- Exact reduction of the first variation on every horizontal slice.
The residual is supported on the intact region, with no measure on either front. -/
theorem D_weak_slice (M : Material) (hb : 0 < b) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hL : b * π / 2 < L)
    (hdrive : ∀ x y, drive x y =
      (strength M b A * z) ^ 2 / (2 * M.E) * deriv (phi A) (D b z x))
    (hη : DamageTest η) (y : ℝ) :
    (∫ x in -L..L, damageIntegrand M b (D b z) drive η x y) =
      2 * M.G / (π * b) * (1 - z ^ 2) *
        ((∫ x in -L..-(b * π / 2), η x y) + ∫ x in b * π / 2..L, η x y) := by
  let r := b * π / 2
  let C := 2 * M.G / (π * b) * (1 - z ^ 2)
  let f (x : ℝ) := damageIntegrand M b (D b z) drive η x y
  have hf : Continuous f := inner_continuous M hb hA hz hdrive hη y
  have h (x : ℝ) (hx : r ≤ |x|) : f x = C * η x y := by
    obtain ⟨hd,hd'⟩ := D_intact hb hz hx
    unfold f C damageIntegrand
    rw [D_driven M hb hA hz hdrive,hd,hd',deriv_const,(alpha_hasDerivAt _).deriv]
    ring
  have h1 : (∫ x in -L..-r, f x) = C * ∫ x in -L..-r, η x y := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (neg_le_neg hL.le)]
    exact fun x hx => h x (by unfold r; linarith [hx.2,neg_le_abs x])
  have h2 : (∫ x in r..L, f x) = C * ∫ x in r..L, η x y := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hL.le]
    exact fun x hx => h x (hx.1.trans (le_abs_self x))
  have h3 : (∫ x in -r..r, f x) = 0 := D_weak_active M hb hA hz hdrive hη y
  change (∫ x in -L..L, f x) = C * ((∫ x in -L..-r, η x y) + ∫ x in r..L, η x y)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-L) (-r))
      (hf.intervalIntegrable (-r) L),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-r) r)
      (hf.intervalIntegrable r L),h1,h2,h3,zero_add,mul_add]

/-- Strong balance in both open regions together with the two-dimensional
variational inequality. The constitutive reduction of the driving force
is the only input concerning the elastic fields. -/
theorem damage_balance (M : Material) {b A z L H : ℝ} {drive : ℝ → ℝ → ℝ}
    (hb : 0 < b) (hA : 0 < A) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hL : b * π / 2 < L) (hH : 0 < H)
    (hdrive : ∀ x y, drive x y =
      (strength M b A * z) ^ 2 / (2 * M.E) * deriv (phi A) (D b z x)) :
    DamageBalance M b L H (D b z) drive := by
  let r := b * π / 2
  have hr : 0 < r := half_pos (mul_pos hb pi_pos)
  have ht : r < L := hL
  have h₁ (x : ℝ) (hx : x ∈ Icc (-L) (-r)) : x ∈ Icc (-L) L ∧ D b z x = 0 :=
    ⟨⟨hx.1,by linarith [hx.2]⟩,(D_intact hb hz (by
      change r ≤ |x|
      linarith [hx.2,neg_le_abs x])).1⟩
  have h₂ (x : ℝ) (hx : x ∈ Icc r L) : x ∈ Icc (-L) L ∧ D b z x = 0 :=
    ⟨⟨by linarith [hx.1],hx.2⟩,(D_intact hb hz (hx.1.trans (le_abs_self x))).1⟩
  refine ⟨D_regular b hz,D_range b hz,D_support hb hz,fun _ h => D_intact hb hz h,
    ⟨(D_intact hb hz (x := -L) (by rw [abs_neg]; exact hL.le.trans (le_abs_self _))).2,
      (D_intact hb hz (hL.le.trans (le_abs_self L))).2⟩,
    fun _ _ => deriv_const _ _,D_active M hb hA hz hdrive,D_inactive M hb hA hz hdrive,
    ?_,?_,?_⟩
  · intro η hη
    refine ⟨fun y => (inner_continuous M hb hA hz hdrive hη y).intervalIntegrable _ _,?_⟩
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (planar_continuous M hb hA hz hdrive hη) (-L) L).intervalIntegrable _ _
  · intro η hη hp
    apply intervalIntegral.integral_nonneg (show -H ≤ H by linarith)
    intro y hy
    rw [D_weak_slice M hb hA hz hL hdrive hη y]
    have hg := M.Gpos
    have hπ := pi_pos
    have hz' : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1,hz.2]
    exact mul_nonneg (by positivity) (add_nonneg
      (intervalIntegral.integral_nonneg (neg_le_neg ht.le)
        (fun x hx => hp x (h₁ x hx).1 y hy (h₁ x hx).2))
      (intervalIntegral.integral_nonneg ht.le
        (fun x hx => hp x (h₂ x hx).1 y hy (h₂ x hx).2)))
  · intro η hη he
    suffices damageWeak M b L H (D b z) drive η = ∫ _ in -H..H, (0 : ℝ) by simpa using this
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : -H ≤ H)]
    intro y hy
    have hl : (∫ x in -L..-r, η x y) = ∫ _ in -L..-r, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (neg_le_neg ht.le)]
      exact fun x hx => he x (h₁ x hx).1 y hy (h₁ x hx).2
    have hh : (∫ x in r..L, η x y) = ∫ _ in r..L, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.le]
      exact fun x hx => he x (h₂ x hx).1 y hy (h₂ x hx).2
    dsimp only
    rw [D_weak_slice M hb hA hz hL hdrive hη y]
    simp [← show r = b * π / 2 by rfl,hl,hh]

end LeanPF.PlaneStress
