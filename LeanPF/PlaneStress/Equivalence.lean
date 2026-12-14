module

public import LeanPF.PlaneStress.Strip

/-! Identify the unparametrized, open, single-band graph from actual strip
solutions. Neither its peak nor its critical opening is an input to the graph. -/

@[expose] public section
namespace LeanPF.PlaneStress
open LeanPF.Wu Real Set MeasureTheory Filter
open scoped Topology

def Graph (M : Material) (ν b A L H T w : ℝ) : Prop :=
  ∃ z ∈ Ioo (0 : ℝ) 1, ∃ R, 0 ≤ T ∧ StripSolution M ν b A L H z T R ∧
    w = excess M ν b A L z T

def Line (F W T w : ℝ) : Prop :=
  ∃ z ∈ Ioo (0 : ℝ) 1, T = F*z ∧ w = W*(1-z)

variable {ν b A z T L H w c B F W : ℝ}

/-- At the centre, the active PDE fixes the nonnegative nominal traction. -/
theorem traction_from_balance (M : Material) (hν : Valid ν) (hb : 0 < b) (hA : 0 < A)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hT : 0 ≤ T)
    (h : DamageBalance M b L H (D b z) (driving M ν b A L z T)) :
    T = strength M b A * z := by
  have hp := mul_pos (strength_pos M hb hA) hz.1
  have h0 : |(0 : ℝ)| < b*π/2 := by rw [abs_zero]; positivity
  have e := (h.active 0 0 h0).symm.trans
    (D_active M hb hA hz (strip_drive M b L hν hA hz hp.le) 0 0 h0)
  rw [strip_drive M b L hν hA hz hT, strip_drive M b L hν hA hz hp.le] at e
  have hd : 0 < deriv (phi A) (D b z 0) := by
    rw [(phi_hasDerivAt A (D_range b hz 0).2).deriv]
    have hy := sub_pos.mpr (D_range b hz 0).2
    positivity
  have e' := (div_left_inj₀ (show 2*M.E ≠ 0 by have := M.Epos; positivity)).mp
    (mul_right_cancel₀ hd.ne' e)
  nlinarith only [e',hT,hp]

theorem constrained_graph (M : Material) (hν : Valid ν) (hb : 0 < b) (hA : 0 < A)
    (hL : b * π / 2 < L) (hH : 0 < H) :
    Graph M ν b A L H T w ↔ Line (strength M b A) (2*(q ν*M.G)/strength M b A) T w := by
  constructor
  · rintro ⟨z,hz,R,ht,h,rfl⟩
    have e := traction_from_balance M hν hb hA hz ht h.2.2.2.2
    rw [e, constrained_opening M ν hb hA hz hL]
    exact ⟨z,hz,rfl,by ring⟩
  rintro ⟨z,hz,rfl,rfl⟩
  refine ⟨z,hz,_,(mul_pos (strength_pos M hb hA) hz.1).le,
    constrained_embedding M hν hb hA hz hL hH,?_⟩
  rw [constrained_opening M ν hb hA hz hL]
  ring

theorem constrained_traction_law (M : Material) (hν : Valid ν) (hb : 0 < b) (hA : 0 < A)
    (hL : b * π / 2 < L) (hH : 0 < H) :
    let F := strength M b A
    Graph M ν b A L H T w ↔ 0 < w ∧ w < 2*(q ν*M.G)/F ∧
      T = F*(1-F*w/(2*(q ν*M.G))) := by
  intro f
  have hf : 0 < f := strength_pos M hb hA
  have hg := mul_pos (q_pos hν) M.Gpos
  have h2 := mul_pos (show (0 : ℝ) < 2 by norm_num) hg
  have hw := div_pos h2 hf
  rw [constrained_graph M hν hb hA hL hH]
  change Line f (2*(q ν*M.G)/f) T w ↔ _
  have hq := q_pos hν
  have hG := M.Gpos
  constructor
  · rintro ⟨t,ht,rfl,rfl⟩
    refine ⟨mul_pos hw (sub_pos.mpr ht.2),mul_lt_of_lt_one_right hw (by linarith [ht.1]),?_⟩
    field_simp
    ring
  rintro ⟨hp,hw',rfl⟩
  refine ⟨1-f*w/(2*(q ν*M.G)), ⟨sub_pos.mpr ((div_lt_one h2).mpr ?_),
    sub_lt_self _ (div_pos (mul_pos hf hp) h2)⟩,rfl,?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ hf).mp hw'
  · rw [sub_sub_cancel]
    field_simp

/-- Recover both intercepts using only two distinct interior observations. -/
theorem line_identification {f g : ℝ} (hf : 0 < f) (hg : 0 < g) :
    (∀ t w, Line F W t w ↔ Line f g t w) ↔ F = f ∧ W = g := by
  constructor
  · intro h
    have point (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
        F*r*g + W*(1-r)*f = f*g := by
      obtain ⟨t,_,h1,h2⟩ := (h _ _).mp ⟨r,hr,rfl,rfl⟩
      rw [h1,h2]
      ring
    have p := point (1/2) (by constructor <;> norm_num)
    have s := point (1/4) (by constructor <;> norm_num)
    exact ⟨mul_right_cancel₀ hg.ne' (by linarith only [p,s]),
      mul_right_cancel₀ hf.ne' (by linarith only [p,s])⟩
  · rintro ⟨rfl,rfl⟩ t w
    rfl

theorem constrained_scale_iff (M : Material) (hν : Valid ν) (hb : 0 < b) (hc : 0 < c)
    (hA : 0 < A) (hB : 0 < B) (hL : b * π / 2 < L) (hC : c * π / 2 < L) (hH : 0 < H) :
    (∀ t w, Graph M ν b A L H t w ↔ Graph M ν c B L H t w) ↔ b*A = c*B := by
  simp only [constrained_graph M hν hb hA hL hH,constrained_graph M hν hc hB hC hH]
  have hr := strength_pos M hc hB
  have hg := mul_pos (q_pos hν) M.Gpos
  rw [line_identification hr (by positivity), ← strength_iff M hb hc hA hB]
  exact and_iff_left_of_imp fun h => by rw [h]

/-- General calibration criterion. Only the target law is prescribed externally. -/
theorem barenblatt_equivalence_iff (M : Material) (hν : Valid ν)
    (hb : 0 < b) (hA : 0 < A) (hF : 0 < F) (hL : b * π / 2 < L) (hH : 0 < H) :
    (∀ t w, Graph M ν b A L H t w ↔ Line F (2*M.G/F) t w) ↔
      ν = 0 ∧ b*A = 2*M.E*M.G/(π*F^2) := by
  have hg := M.Gpos
  have hπ := pi_pos
  simp only [constrained_graph M hν hb hA hL hH]
  rw [line_identification hF (by positivity)]
  have cal : strength M b A = F ↔ b*A = 2*M.E*M.G/(π*F^2) := by
    have h := strength_iff M hb hb hA (calibrated_pos M hF hb)
    rw [strength_calibrated M hF hb] at h
    rw [h]
    unfold calibrated lch
    field_simp
  constructor
  · rintro ⟨e,w⟩
    rw [e,div_left_inj₀ hF.ne'] at w
    have eq := mul_right_cancel₀ hg.ne' (show q ν*M.G = 1*M.G by linarith only [w])
    unfold q at eq
    exact ⟨by nlinarith only [eq],cal.mp e⟩
  · rintro ⟨rfl,h⟩
    rw [cal.mpr h]
    simp [q]

theorem constrained_traction_work (M : Material) (hν : Valid ν) (hb : 0 < b) (hA : 0 < A) :
    let f := strength M b A
    (∫ w in (0 : ℝ)..(2*(q ν*M.G)/f), f*(1-f*w/(2*(q ν*M.G)))) = q ν*M.G := by
  intro f
  have h := surface_work_split (strength_pos M hb hA) (mul_pos (q_pos hν) M.Gpos)
    le_rfl zero_le_one
  rw [surface_integral le_rfl zero_le_one] at h
  simpa only [sub_zero,mul_one,mul_zero,zero_mul,zero_div,add_zero] using h

theorem simultaneous_matching_impossible (M : Material) (hν : Valid ν) (h : ν ≠ 0)
    (hb : 0 < b) (hA : 0 < A) (F : ℝ) :
    let f := strength M b A
    ¬ (f = F ∧ (∫ w in (0 : ℝ)..(2*(q ν*M.G)/f), f*(1-f*w/(2*(q ν*M.G)))) = M.G) := by
  intro f he
  have hq : q ν*M.G < M.G := mul_lt_of_lt_one_left M.Gpos
    (sub_lt_self _ (sq_pos_of_ne_zero h))
  exact hq.ne ((constrained_traction_work M hν hb hA).symm.trans he.2)

theorem constrained_separation_limit (M : Material) (ν : ℝ) (hb : 0 < b) (hA : 0 < A)
    (hL : b * π / 2 < L) :
    Tendsto (fun z => excess M ν b A L z (strength M b A*z)) (𝓝[>] 0)
      (𝓝 (2*(q ν*M.G)/strength M b A)) := by
  have hh := (jump_limit M hb hA).const_mul (q ν)
  rw [show q ν * (2*M.G / strength M b A) = 2*(q ν*M.G)/strength M b A by ring] at hh
  apply hh.congr'
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with z hz
  rw [constrained_opening M ν hb hA hz hL,(profile_is_band M hb hA hz.1 hz.2).jump,
    profile_center hz.1.le]

end LeanPF.PlaneStress
