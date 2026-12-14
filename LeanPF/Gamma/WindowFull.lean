module

public import LeanPF.Gamma.Confined
public import LeanPF.Gamma.Band

/-!
# Full confined minimum law for finite k

Here s is the opening divided by the critical displacement, so the prescribed
angular displacement is πs. The cost is in the angular energy units of
windowDensity, i.e. π times the energy normalized by the fracture energy.
-/

@[expose] public section
namespace LeanPF.Gamma

open Real Set MeasureTheory Filter
open scoped Topology

variable {R T k β s : ℝ}

/-- The opening where the elastic branch meets the partially damaged branch. -/
noncomputable def windowThreshold (T k : ℝ) := T * (1 - k) / π

noncomputable def finiteSeparation (T k β : ℝ) := (β - T * k * turn T β) / π

noncomputable def windowAngle (T k : ℝ) := Function.invFunOn (finiteSeparation T k) (Icc T π)

theorem finiteSeparation_start (hT : T ∈ Ioo (0 : ℝ) π) (k : ℝ) :
    finiteSeparation T k T = windowThreshold T k := by
  rw [finiteSeparation,turn_start hT,windowThreshold]
  ring

theorem finiteSeparation_end (T k : ℝ) : finiteSeparation T k π = 1 := by
  simp [finiteSeparation,turn_end,pi_ne_zero]

theorem finiteSeparation_strictMono (hT : T ∈ Ioo (0 : ℝ) π)
    (hk : 0 < k) (h1 : k < 1) : StrictMonoOn (finiteSeparation T k) (Icc T π) := by
  have he (x : ℝ) :
      finiteSeparation T k x = (1 - k) * (x / π) + k * separation T x := by
    unfold finiteSeparation separation
    ring
  intro x hx y hy h
  rw [he,he]
  exact add_lt_add (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right h pi_pos) (sub_pos.mpr h1))
    (mul_lt_mul_of_pos_left (separation_strictMono hT hx hy h) hk)

theorem finiteSeparation_inverse (hT : T ∈ Ioo (0 : ℝ) π)
    (hk : 0 < k) (h1 : k < 1) (hs : s ∈ Icc (windowThreshold T k) 1) :
    windowAngle T k s ∈ Icc T π ∧ finiteSeparation T k (windowAngle T k s) = s ∧
      ∀ β ∈ Icc T π, finiteSeparation T k β = s → β = windowAngle T k s := by
  have hc : Continuous (finiteSeparation T k) := by unfold finiteSeparation turn; fun_prop
  have he : ∃ x ∈ Icc T π, finiteSeparation T k x = s :=
    intermediate_value_Icc hT.2.le hc.continuousOn
      (show s ∈ Icc (finiteSeparation T k T) (finiteSeparation T k π) by
        rwa [finiteSeparation_start hT,finiteSeparation_end])
  have hβ := Function.invFunOn_mem he
  have hh := Function.invFunOn_eq he
  exact ⟨hβ,hh,fun _ hm h => (finiteSeparation_strictMono hT hk h1).injOn hm hβ
    (h.trans hh.symm)⟩

theorem windowAngle_strictMono (hT : T ∈ Ioo (0 : ℝ) π) (hk : 0 < k) (h1 : k < 1) :
    StrictMonoOn (windowAngle T k) (Icc (windowThreshold T k) 1) := by
  intro x hx y hy h
  obtain ⟨ha,he,_⟩ := finiteSeparation_inverse hT hk h1 hx
  obtain ⟨hb,hf,_⟩ := finiteSeparation_inverse hT hk h1 hy
  exact (finiteSeparation_strictMono hT hk h1).lt_iff_lt ha hb |>.mp (by rwa [he,hf])

/-- Angular energy as a function of the normalized displacement. -/
noncomputable def windowFull (R k s : ℝ) :=
  if s ≤ windowThreshold (2 * R) k then (π * s) ^ 2 / (2 * R * (1 - k))
  else if s < 1 then
    let β := windowAngle (2 * R) k s
    2 * R * (1 - k * turn (2 * R) β ^ 2) + 2 * (cos (2 * R) - cos β) / sin (2 * R)
  else 2 * R + 2 * (cos (2 * R) + 1) / sin (2 * R)

/-- The normalized elastic test is obtained by changing units in the
unrestricted cell bound, with its affine witness. -/
theorem confined_elastic (hR : 0 < R) (hπ : R < π / 2) (hk : 0 < k) (h1 : k < 1)
    (hs : 0 ≤ s) (hs' : s ≤ windowThreshold (2 * R) k) :
    IsLeast {r | ∃ u v, WindowTest R (π * s) u v ∧ windowCost R k u v = r}
      ((π * s) ^ 2 / (2 * R * (1 - k))) := by
  let E := 2 / (1 - k)
  let A := 1 / (1 - k)
  let l := windowThreshold (2 * R) k
  have hπ' := Real.pi_pos
  have hp := sub_pos.mpr h1
  have hE : 0 < E := by unfold E; positivity
  have hA : 0 < A := by unfold A; positivity
  have hd : -R < R := by linarith
  have hl : l = (R - -R) / (π * A) := by
    unfold l windowThreshold A
    field_simp
    ring
  have hl' : l < 1 := by
    apply (div_lt_iff₀ hπ').mpr
    nlinarith
  have hf : sqrt (2 * E * π / (π * A)) = 2 := by
    rw [show 2 * E * π / (π * A) = (2 : ℝ) ^ 2 by unfold E A; field_simp]
    exact Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
  have hload : sqrt (2 * E * π / (π * A)) * |π * s| / (2 * π) = s := by
    rw [hf,abs_of_nonneg (mul_nonneg hπ'.le hs)]
    field_simp
  have hcost : cost l s = s ^ 2 / l := by rw [cost,ite_eq_left hl',ite_eq_left hs']
  have hvalue : (π * s) ^ 2 / (2 * R * (1 - k)) = π * cost l s := by
    rw [hcost]
    unfold l windowThreshold
    field_simp
  have hnorm {u v : ℝ → ℝ} (h : Admissible (-R) R u v) :
      windowCost R k u v = ∫ t in -R..R, density E π 1 A u v t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hd.le]
    exact fun t ht => window_normalization h1 (h.range t ht)
  have hlo {u v : ℝ → ℝ} (h : WindowTest R (π * s) u v) :
      π * cost l s ≤ windowCost R k u v := by
    obtain ⟨ha,hlv,hrv,hu⟩ := h
    have he := ha.cell_bound_intact hE hπ' zero_lt_one hA hd hlv hrv
    rw [hu,hload,← hl] at he
    rwa [hnorm ha]
  rw [hvalue]
  constructor
  · obtain ⟨u,v,h,hu,hv,ha,hd',_,he⟩ := cell_elastic (a := -R) (d := R) (U := 0)
      (V := π * s) hE hπ' zero_lt_one hA hd hl (by simpa using hload.symm) hcost
    have hw : WindowTest R (π * s) u v := ⟨h,ha,hd',by rw [hv,hu,sub_zero]⟩
    exact ⟨u,v,hw,le_antisymm ((hnorm h).trans_le he) (hlo hw)⟩
  rintro _ ⟨u,v,h,rfl⟩
  exact hlo h

/-- At every opening strictly below saturation the minimum is attained.
The partially damaged branch uses the inverse on the physical angle interval. -/
theorem window_full_isLeast (hR : 0 < R) (hπ : R < π / 2) (hk : 0 < k)
    (h1 : k < 1) (hs : s ∈ Ico (0 : ℝ) 1) :
    IsLeast {r | ∃ u v, WindowTest R (π * s) u v ∧ windowCost R k u v = r}
      (windowFull R k s) := by
  unfold windowFull
  split
  next hs' => exact confined_elastic hR hπ hk h1 hs.1 hs'
  next hs' =>
    rw [ite_eq_left hs.2]
    have hT : 2 * R ∈ Ioo (0 : ℝ) π := ⟨by linarith,by linarith⟩
    let β := windowAngle (2 * R) k s
    obtain ⟨hβ,he,_⟩ := finiteSeparation_inverse hT hk h1
      (show s ∈ Icc (windowThreshold (2 * R) k) 1 from ⟨(not_le.mp hs').le,hs.2.le⟩)
    have hL : 2 * R < β := by
      apply ((finiteSeparation_strictMono hT hk h1).lt_iff_lt
        (left_mem_Icc.mpr hT.2.le) hβ).mp
      rw [finiteSeparation_start hT,he]
      exact not_le.mp hs'
    have hU : β < π := by
      apply ((finiteSeparation_strictMono hT hk h1).lt_iff_lt hβ
        (right_mem_Icc.mpr hT.2.le)).mp
      rw [finiteSeparation_end,he]
      exact hs.2
    have he' : β - 2 * R * k * turn (2 * R) β = π * s := by
      rw [← he, finiteSeparation,mul_div_cancel₀ _ pi_ne_zero]
    have him := confined_minimum (B := β / 2) hR (by linarith) (by linarith) hk h1
    rw [show 2 * (β / 2) = β by ring, he'] at him
    exact him

/-- All three branches at fixed 0 < k < 1. The prescribed displacement
is nonnegative. The saturation statement is an infimum. -/
theorem window_full_isGLB (hR : 0 < R) (hπ : R < π / 2) (hk : 0 < k)
    (h1 : k < 1) (hs : 0 ≤ s) :
    IsGLB {r | ∃ u v, WindowTest R (π * s) u v ∧ windowCost R k u v = r}
      (windowFull R k s) := by
  rcases lt_or_ge s 1 with h|h
  · exact (window_full_isLeast hR hπ hk h1 ⟨hs,h⟩).isGLB
  have ht : windowThreshold (2 * R) k < 1 := by
    apply (div_lt_iff₀ pi_pos).mpr
    nlinarith
  rw [windowFull,ite_eq_right (ht.trans_le h).not_ge,ite_eq_right h.not_gt]
  exact confined_saturated hR hπ hk h1 (le_mul_of_one_le_right pi_pos.le h)

private theorem finiteSeparation_limit {k : ℕ → ℝ} (ht : Tendsto k atTop (𝓝 1)) (T x : ℝ) :
    Tendsto (fun n => finiteSeparation T (k n) x) atTop (𝓝 (separation T x)) := by
  simpa only [finiteSeparation,separation,mul_one] using
    (((ht.const_mul T).mul_const (turn T x)).const_sub x).div_const π

theorem windowAngle_limit {k : ℕ → ℝ} (hT : T ∈ Ioo (0 : ℝ) π)
    (hβ : β ∈ Icc T π) (hs : s ∈ Ioc (0 : ℝ) 1) (he : separation T β = s)
    (hk : ∀ n, k n ∈ Ioo (0 : ℝ) 1) (ht : Tendsto k atTop (𝓝 1)) :
    Tendsto (fun n => windowAngle T (k n) s) atTop (𝓝 β) := by
  have h := finiteSeparation_limit ht T T
  rw [separation_start hT] at h
  have hv : ∀ᶠ n in atTop, windowAngle T (k n) s ∈ Icc T π ∧
      finiteSeparation T (k n) (windowAngle T (k n) s) = s := by
    filter_upwards [h.eventually (gt_mem_nhds hs.1)] with n hn
    rw [finiteSeparation_start hT] at hn
    obtain ⟨hh,hh',_⟩ := finiteSeparation_inverse hT (hk n).1 (hk n).2
      (show s ∈ Icc (windowThreshold T (k n)) 1 from ⟨hn.le,hs.2⟩)
    exact ⟨hh,hh'⟩
  apply tendsto_order.mpr
  constructor
  · intro x hx
    rcases lt_or_ge x T with h'|h'
    · exact hv.mono (fun _ hn => h'.trans_le hn.1.1)
    have hm : x ∈ Icc T π := ⟨h',hx.le.trans hβ.2⟩
    have hl := (separation_strictMono hT hm hβ hx).trans_eq he
    filter_upwards [hv,(finiteSeparation_limit ht T x).eventually (gt_mem_nhds hl)]
      with n hn hn'
    exact ((finiteSeparation_strictMono hT (hk n).1 (hk n).2).lt_iff_lt hm hn.1).mp
      (hn'.trans_eq hn.2.symm)
  intro x hx
  rcases lt_or_ge π x with h'|h'
  · exact hv.mono (fun _ hn => hn.1.2.trans_lt h')
  have hm : x ∈ Icc T π := ⟨hβ.1.trans hx.le,h'⟩
  have hl := he.symm.trans_lt (separation_strictMono hT hβ hm hx)
  filter_upwards [hv,(finiteSeparation_limit ht T x).eventually (lt_mem_nhds hl)]
    with n hn hn'
  exact ((finiteSeparation_strictMono hT (hk n).1 (hk n).2).lt_iff_lt hn.1 hm).mp
    (hn.2.trans_lt hn')

/-- Pointwise convergence of the finite-k minimum values at fixed opening,
including the elastic origin and saturation endpoint. -/
theorem window_limit {k : ℕ → ℝ} (hR : 0 < R) (hπ : R < π / 2)
    (hs : s ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (2 * R) π) (he : separation (2 * R) β = s)
    (hk : ∀ n, k n ∈ Ioo (0 : ℝ) 1) (ht : Tendsto k atTop (𝓝 1)) :
    Tendsto (fun n => windowFull R (k n) s) atTop (𝓝 (π * confined (2 * R) β)) := by
  have hT : 2 * R ∈ Ioo (0 : ℝ) π := ⟨by linarith,by linarith⟩
  rcases hs.1.eq_or_lt with h|h
  · have hh := (separation_strictMono hT).injOn hβ (left_mem_Icc.mpr hT.2.le)
      (he.trans (h.symm.trans (separation_start hT).symm))
    rw [hh,confined_start hT,mul_zero,← h]
    apply tendsto_const_nhds.congr
    intro n
    have hpos : 0 ≤ windowThreshold (2 * R) (k n) :=
      div_nonneg (mul_nonneg hT.1.le (sub_nonneg.mpr (hk n).2.le)) pi_pos.le
    simp [windowFull,hpos]
  have hw := finiteSeparation_limit ht (2 * R) (2 * R)
  rw [separation_start hT] at hw
  have hx : ∀ᶠ n in atTop, windowThreshold (2 * R) (k n) < s := by
    simpa only [finiteSeparation_start hT] using hw.eventually (gt_mem_nhds h)
  rcases hs.2.eq_or_lt with h'|h'
  · have hh := (separation_strictMono hT).injOn hβ (right_mem_Icc.mpr hT.2.le)
      (he.trans (h'.trans (separation_end _).symm))
    rw [hh,confined,mul_div_cancel₀ _ pi_ne_zero,turn_end,cos_pi]
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with n hn
    rw [windowFull,ite_eq_right hn.not_ge,ite_eq_right (not_lt.mpr h'.ge)]
    ring
  have ha := windowAngle_limit hT hβ ⟨h,hs.2⟩ he hk ht
  have hp := ((continuous_sin.tendsto β).comp ha).div_const (sin (2 * R))
  have hc := (continuous_cos.tendsto β).comp ha
  have hz := (((ht.mul (hp.pow 2)).const_sub 1).const_mul (2 * R)).add
    (((hc.const_sub (cos (2 * R))).const_mul 2).div_const (sin (2 * R)))
  rw [one_mul] at hz
  rw [confined,mul_div_cancel₀ _ pi_ne_zero]
  apply hz.congr'
  filter_upwards [hx] with n hn
  rw [windowFull,ite_eq_right hn.not_ge,ite_eq_left h']
  rfl

end LeanPF.Gamma
