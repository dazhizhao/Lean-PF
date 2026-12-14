module

public import LeanPF.Gamma.Cell
public import LeanPF.Gamma.Energy

/-!
# A direct cell lower bound in the physical coordinate

For the least integrity m, the dual stress is capped at m times the effective
strength. The remaining gradient cost is calibrated on either side of a
minimum. The endpoint penalty requires no extension of the competitor.
-/

@[expose] public section
namespace LeanPF.Gamma

open Real Set MeasureTheory LeanPF.Wu
open scoped Topology

/-- The truncated tangent of the cohesive law is an upper support. -/
theorem surface_support {m w : ℝ} (hm : 0 ≤ m) :
    surface w ≤ (1 - m) ^ 2 + 2 * m * w := by
  rcases le_total w 1 with h|h
  · rw [surface_quadratic h]
    linarith only [sq_nonneg (m - (1 - w))]
  rw [surface_saturated h]
  linarith only [sq_nonneg m,mul_nonneg hm (sub_nonneg.mpr h)]

/-- The stress may be capped below the elastic prediction. If the cap is
inactive, the selected crack opening vanishes. -/
theorem cost_dual_bound {l s m : ℝ} (hl : 0 < l) (hs : 0 ≤ s) (hm : 0 ≤ m) :
    let q := min m (s / l)
    cost l s ≤ (1 - m) ^ 2 + 2 * q * s - l * q ^ 2 := by
  let q := min m (s / l)
  have hw : 0 ≤ s - l * q := sub_nonneg.mpr
    (by rw [mul_comm]; exact (le_div_iff₀ hl).mp (min_le_right _ _))
  have he : (m - q) * (s - l * q) = 0 := by
    rcases le_total m (s / l) with h|h
    · simp [q,min_eq_left h]
    · simp [q,min_eq_right h,mul_div_cancel₀ _ hl.ne']
  have h := (cost_le_split hl hs hw).trans (add_le_add_right (surface_support hm) _)
  rw [sub_sub_cancel,show (l * q) ^ 2 / l = l * q ^ 2 by field_simp] at h
  linarith only [h,he]

/-- At m = 0 the potential is defined directly, including at zero integrity. -/
noncomputable def potential (m r : ℝ) :=
  if m = 0 then Real.sqrt (1 - r ^ 2) else calibrand m r

theorem potential_continuous {m : ℝ} (hm : 0 ≤ m) : Continuous (potential m) := by
  unfold potential
  rcases hm.eq_or_lt with h|h
  · subst m
    simp only [↓reduceIte]
    fun_prop
  · simpa [h.ne'] using calibrand_continuous h

theorem potential_integral {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) :
    4 * (∫ r in m..1, potential m r) = π * (1 - m) ^ 2 := by
  rcases hm.1.eq_or_lt with h|h
  · subst m
    simp only [potential, ↓reduceIte, sub_zero, one_pow, mul_one]
    have he := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun u : ℝ => Real.sqrt (1 - u ^ 2)) 1
    rw [sub_self, sub_zero] at he
    rw [← he]
    simp_rw [show ∀ d : ℝ, 1 - (1 - d) ^ 2 = 2 * d - d ^ 2 by intro d; ring]
    exact normalization
  simpa [potential,h.ne'] using (calibration_integral h hm.2).2

private theorem potential_sq {m r : ℝ} (hm : 0 ≤ m) (hr : r ∈ Icc m 1) (hr0 : 0 < r) :
    potential m r ^ 2 = 1 - r ^ 2 - m ^ 2 * (1 / r ^ 2 - 1) := by
  rcases hm.eq_or_lt with h|h
  · subst m
    simp [potential, Real.sq_sqrt (by nlinarith [hr.2] : 0 ≤ 1 - r ^ 2)]
  simpa [potential,h.ne'] using calibrand_sq h hr

theorem potential_tail {m t : ℝ} (hm : 0 ≤ m) (ht : t ∈ Icc m 1) :
    (∫ r in t..1, potential m r) ≤ 1 - t := by
  suffices (∫ r in t..1, potential m r) ≤ ∫ _ in t..(1 : ℝ), (1 : ℝ) by
    simpa [intervalIntegral.integral_const] using this
  apply intervalIntegral.integral_mono_on ht.2
    ((potential_continuous hm).intervalIntegrable _ _) intervalIntegrable_const
  intro r hr
  have hr0 := ht.1.trans hr.1
  rcases (hm.trans hr0).eq_or_lt with h|h
  · have he := le_antisymm (hr0.trans h.ge) hm
    simp [potential,he,← h]
  have hq := sub_nonneg.mpr ((le_div_iff₀ (sq_pos_of_pos h)).mpr
    (by nlinarith [hr.2] : 1 * r ^ 2 ≤ 1))
  have hsq := potential_sq hm ⟨hr0,hr.2⟩ h
  nlinarith only [hsq,sq_nonneg r,mul_nonneg (sq_nonneg m) hq,
    sq_nonneg (potential m r - 1)]

private theorem elastic_square {k : ℝ} (hk : 0 < k) (e t : ℝ) :
    t * e ≤ k / 2 * e ^ 2 + t ^ 2 / (2 * k) := by
  field_simp
  linarith only [sq_nonneg (k * e - t)]

private theorem elastic_dual {E G b A f m r q : ℝ} (hE : 0 < E) (hG : 0 < G)
    (hb : 0 < b) (hA : 0 < A) (hf : f ^ 2 = 2 * E * G / (π * A))
    (hm : 0 ≤ m) (hr : r ∈ Icc m 1) (hq : q ^ 2 ≤ m ^ 2) (e : ℝ) :
    f * q * e ≤ E / 2 * weight b A r * e ^ 2 + G * q ^ 2 / (π * A) +
      G / (π * b) * (1 - r ^ 2 - potential m r ^ 2) := by
  have hp := Real.pi_pos
  rcases (hm.trans hr.1).eq_or_lt with h|h
  · have h0 := le_antisymm (hr.1.trans h.ge) hm
    have hq0 : q = 0 := by nlinarith
    simp [← h,h0,hq0,potential,weight]
  have hden := denominator hb hA ⟨h.le,hr.2⟩
  have hk := mul_pos hE (div_pos (sq_pos_of_pos h) hden)
  have he : (f * q) ^ 2 / (2 * (E * weight b A r)) =
      G * q ^ 2 / (π * A) + G / (π * b) * (q ^ 2 * (1 / r ^ 2 - 1)) := by
    rw [mul_pow,hf,weight]
    field_simp
  have hh := elastic_square (k := E * weight b A r) hk e (f * q)
  rw [he] at hh
  have hn := sub_nonneg.mpr ((le_div_iff₀ (sq_pos_of_pos h)).mpr
    (by nlinarith [hr.2] : 1 * r ^ 2 ≤ 1))
  rw [potential_sq hm hr h, sub_sub_cancel]
  linarith only [hh, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq hn)
    (div_pos hG (mul_pos hp hb)).le]

theorem pointwise_calibration {E G b A f m q σ : ℝ} {u v : ℝ → ℝ} {x : ℝ}
    (hE : 0 < E) (hG : 0 < G) (hb : 0 < b) (hA : 0 < A)
    (hf : f ^ 2 = 2 * E * G / (π * A)) (hm : 0 ≤ m) (hv : v x ∈ Icc m 1)
    (hq : q ^ 2 ≤ m ^ 2) (hσ : σ ^ 2 = 1) :
    (2 * G / π * σ) * (potential m (v x) * deriv v x) ≤
      density E G b A u v x - f * q * deriv u x + G * q ^ 2 / (π * A) := by
  have hp := Real.pi_pos
  have h := elastic_dual hE hG hb hA hf hm hv hq (deriv u x)
  have hg := mul_nonneg (div_pos hG (mul_pos hp hb)).le
    (sq_nonneg (b * deriv v x - σ * potential m (v x)))
  rw [sub_sq, mul_pow σ, hσ] at hg
  have haux : G / π * ((1 - v x ^ 2) / b + b * deriv v x ^ 2) -
      (2 * G / π * σ) * (potential m (v x) * deriv v x) =
      G / (π * b) * (1 - v x ^ 2 - potential m (v x) ^ 2) +
        G / (π * b) * ((b * deriv v x) ^ 2 -
          2 * (b * deriv v x) * (σ * potential m (v x)) + 1 * potential m (v x) ^ 2) := by
    field_simp
    ring
  unfold density
  unfold weight at h
  linarith only [h,haux,hg]

/-- The derivative bound for the primitive is only needed on the compact range.
This is the AC chain-rule argument of the Phase 2 calibration. -/
private theorem calibrated_side {m a d k : ℝ} {v R : ℝ → ℝ} (had : a ≤ d) (hm : 0 ≤ m)
    (hv : ∀ x ∈ Icc a d, v x ∈ Icc m 1) (hd : AbsolutelyContinuousOnInterval v a d)
    (hR : IntervalIntegrable R volume a d)
    (hp : ∀ x ∈ Icc a d, k * (potential m (v x) * deriv v x) ≤ R x) :
    k * (∫ r in v a..v d, potential m r) ≤ ∫ x in a..d, R x := by
  have h := potential_continuous hm
  let P (r : ℝ) := ∫ t in v a..r, potential m t
  have hP (r : ℝ) : HasDerivAt P (potential m r) r := intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable _ _) h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have hy : MapsTo v (uIcc a d) (Icc m 1) := by
    rw [uIcc_of_le had]
    exact fun {_} hx => hv _ hx
  obtain ⟨t, _, ht⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc m 1).Nonempty from ⟨v a, hy left_mem_uIcc⟩)
    (continuous_nnNorm.comp h).continuousOn
  have hL := (convex_Icc m (1 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (C := ‖potential m t‖₊) (fun x _ => (hP x).hasDerivWithinAt)
    (fun x hx => isMaxOn_iff.mp ht x hx)
  have hcomp := hL.comp_absolutelyContinuousOnInterval hy hd
  have he : (∫ x in a..d, potential m (v x) * deriv v x) = ∫ r in v a..v d, potential m r := by
    calc
      _ = ∫ x in a..d, deriv (P ∘ v) x := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hd.ae_differentiableAt] with x hx hm'
        exact ((hP (v x)).comp x (hx (uIoc_subset_uIcc hm')).hasDerivAt).deriv.symm
      _ = _ := by rw [hcomp.integral_deriv_eq_sub]; simp [P]
  rw [← he,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on had ((hd.intervalIntegrable_deriv.continuousOn_mul
    (h.comp_continuousOn hd.continuousOn)).const_mul k) hR hp

private theorem calibrated_interval {m a d c G : ℝ} {v R : ℝ → ℝ}
    (hc : c ∈ Icc a d) (hG : 0 < G) (hm : 0 ≤ m) (hmin : v c = m)
    (hv : ∀ x ∈ Icc a d, v x ∈ Icc m 1) (hd : AbsolutelyContinuousOnInterval v a d)
    (hR : IntervalIntegrable R volume a d)
    (hp : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ x ∈ Icc a d,
      (2 * G / π * σ) * (potential m (v x) * deriv v x) ≤ R x) :
    G * (1 - m) ^ 2 - 2 * G / π * (2 - v a - v d) ≤ ∫ x in a..d, R x := by
  have had := hc.1.trans hc.2
  have hL : Icc a c ⊆ Icc a d := Icc_subset_Icc_right hc.2
  have hR' : Icc c d ⊆ Icc a d := Icc_subset_Icc_left hc.1
  have hl : uIcc a c ⊆ uIcc a d := by rwa [uIcc_of_le hc.1,uIcc_of_le had]
  have hr : uIcc c d ⊆ uIcc a d := by rwa [uIcc_of_le hc.2,uIcc_of_le had]
  have hx := add_le_add (calibrated_side hc.1 hm (fun _ h => hv _ (hL h)) (hd.mono hl)
    (hR.mono_set hl) (fun _ h => hp (-1) (by norm_num) _ (hL h)))
    (calibrated_side hc.2 hm (fun _ h => hv _ (hR' h)) (hd.mono hr)
      (hR.mono_set hr) (fun _ h => hp 1 (by norm_num) _ (hR' h)))
  rw [intervalIntegral.integral_add_adjacent_intervals (hR.mono_set hl) (hR.mono_set hr),
    hmin,intervalIntegral.integral_symm (b := v a)] at hx
  have hcont := potential_continuous hm
  have htail (t : ℝ) (ht : t ∈ Icc m 1) :
      (∫ r in m..1, potential m r) ≤ (∫ r in m..t, potential m r) + (1 - t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable m t) (hcont.intervalIntegrable t 1)]
    exact add_le_add_right (potential_tail hm ht) _
  have ht := add_le_add (htail _ (hv a (left_mem_Icc.mpr had)))
    (htail _ (hv d (right_mem_Icc.mpr had)))
  have hnorm := potential_integral ⟨hm, hmin.ge.trans (hv c hc).2⟩
  have hπ := Real.pi_pos
  have hnorm' : 2 * (2 * G / π) * (∫ r in m..1, potential m r) = G * (1 - m) ^ 2 := by
    field_simp
    linarith only [hnorm]
  linarith only [hx, hnorm', mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * G / π)]

/-- Physical cell lower bound for arbitrary AC competitors and arbitrary endpoint
integrities. It applies also to long rods and to competitors reaching zero integrity. -/
theorem cell_lower_bound {E G b A a d : ℝ} {u v : ℝ → ℝ}
    (hE : 0 < E) (hG : 0 < G) (hb : 0 < b) (hA : 0 < A) (had : a < d)
    (hv : ∀ x ∈ Icc a d, v x ∈ Icc (0 : ℝ) 1)
    (hu : AbsolutelyContinuousOnInterval u a d) (hvu : AbsolutelyContinuousOnInterval v a d)
    (hu2 : IntervalIntegrable (fun x => deriv u x ^ 2) volume a d)
    (hv2 : IntervalIntegrable (fun x => deriv v x ^ 2) volume a d) :
    G * cost ((d - a) / (π * A)) (sqrt (2 * E * G / (π * A)) * |u d - u a| / (2 * G)) -
      2 * G / π * (2 - v a - v d) ≤ ∫ x in a..d, density E G b A u v x := by
  have H : Admissible a d u v := ⟨hv,hu,hvu,hu2,hv2⟩
  have hi := H.integrable had hb hA E G
  have hvc : ContinuousOn v (Icc a d) := by simpa only [uIcc_of_le had.le] using hvu.continuousOn
  obtain ⟨c,hc,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr had.le) hvc
  have hm := (hv c hc).1
  have hvm (x : ℝ) (hx : x ∈ Icc a d) : v x ∈ Icc (v c) 1 :=
    ⟨isMinOn_iff.mp hmin x hx,(hv x hx).2⟩
  let f := sqrt (2 * E * G / (π * A))
  let l := (d - a) / (π * A)
  let s := f * |u d - u a| / (2 * G)
  let p := min (v c) (s / l)
  have hπ := Real.pi_pos
  have hf : f ^ 2 = 2 * E * G / (π * A) := Real.sq_sqrt (by positivity)
  have hl : 0 < l := div_pos (sub_pos.mpr had) (by positivity)
  have hs : 0 ≤ s := by unfold s f; positivity
  have hp : 0 ≤ p := le_min hm (div_nonneg hs hl.le)
  obtain ⟨q,hq,hqe⟩ : ∃ q : ℝ, q ^ 2 = p ^ 2 ∧ q * (u d - u a) = p * |u d - u a| := by
    rcases le_total 0 (u d - u a) with h|h
    · exact ⟨p,rfl,by rw [abs_of_nonneg h]⟩
    exact ⟨-p,neg_sq _,by rw [abs_of_nonpos h]; ring⟩
  have hqm := hq.le.trans (pow_le_pow_left₀ hp (min_le_left _ _) 2)
  have hj := hu.intervalIntegrable_deriv.const_mul (f * q)
  have hk : IntervalIntegrable (fun _ => G * q ^ 2 / (π * A)) volume a d :=
    intervalIntegrable_const
  have h := calibrated_interval hc hG hm rfl hvm hvu ((hi.sub hj).add hk)
    (fun σ hσ x hx => pointwise_calibration hE hG hb hA hf hm (hvm x hx) hqm hσ)
  rw [intervalIntegral.integral_add (hi.sub hj) hk, intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_const_mul, hu.integral_deriv_eq_sub, intervalIntegral.integral_const,
    smul_eq_mul] at h
  have hwork : f * q * (u d - u a) = G * (2 * p * s) := by
    rw [mul_assoc,hqe]
    unfold s
    field_simp
  have hscale : (d - a) * (G * q ^ 2 / (π * A)) = G * (l * p ^ 2) := by
    rw [hq]
    unfold l
    ring
  change G * cost l s - _ ≤ _
  have he : cost l s ≤ (1 - v c) ^ 2 + 2 * p * s - l * p ^ 2 := cost_dual_bound hl hs hm
  linarith only [h,hwork,hscale,mul_le_mul_of_nonneg_left he hG.le]

theorem Admissible.cell_bound {E G b A a d : ℝ} {u v : ℝ → ℝ}
    (h : Admissible a d u v) (hE : 0 < E) (hG : 0 < G) (hb : 0 < b)
    (hA : 0 < A) (had : a < d) :
    G * cost ((d - a) / (π * A)) (sqrt (2 * E * G / (π * A)) * |u d - u a| / (2 * G)) -
      2 * G / π * (2 - v a - v d) ≤ ∫ x in a..d, density E G b A u v x :=
  cell_lower_bound hE hG hb hA had h.range h.acU h.acV h.sqU h.sqV

theorem Admissible.cell_bound_intact {E G b A a d : ℝ} {u v : ℝ → ℝ}
    (h : Admissible a d u v) (hE : 0 < E) (hG : 0 < G) (hb : 0 < b)
    (hA : 0 < A) (had : a < d) (ha : v a = 1) (hd : v d = 1) :
    G * cost ((d - a) / (π * A)) (sqrt (2 * E * G / (π * A)) * |u d - u a| / (2 * G)) ≤
      ∫ x in a..d, density E G b A u v x := by
  have he := h.cell_bound hE hG hb hA had
  rw [ha,hd,show (2 : ℝ) - 1 - 1 = 0 by norm_num,mul_zero,sub_zero] at he
  exact he

end LeanPF.Gamma
