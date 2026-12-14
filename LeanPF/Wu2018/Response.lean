module

public import Mathlib.Tactic.LinearCombination
public import LeanPF.Foundations.Integrals
public import LeanPF.Wu2018.Model
public import LeanPF.Wu2018.Profile

/-! # From the one-dimensional active balance to the W18 traction law -/

@[expose] public section
open Real Set MeasureTheory Filter
open scoped Topology
namespace LeanPF.Wu

/-- W18 (2.25) with a fixed symmetric band, written on its right half in physical x. -/
noncomputable def opening (M : Material) (b A σ T : ℝ) (u : ℝ → ℝ) :=
  2*σ/M.E * ∫ x in (0 : ℝ)..b*T, (1 / omega A (u (x/b)) - 1)

/-- W17 (B.1a) and (B.2) in t=x/b. T is the first zero, u is damage and v its slope.
The stress is the constant furnished by one-dimensional equilibrium. -/
structure Band (M : Material) (b A σ T : ℝ) (u v : ℝ → ℝ) : Prop where
  scale : 0 < b
  coeff : 0 < A
  tension : 0 ≤ σ
  span : 0 < T
  field : ContinuousOn u (Icc 0 T)
  slope : ContinuousOn v (Icc 0 T)
  unsaturated : ∀ t ∈ Icc 0 T, u t < 1
  active : ∀ t ∈ Ioo 0 T, HasDerivAt u (v t) t ∧ ∃ q, HasDerivAt v q t ∧
    σ^2/(2*M.E)*deriv (phi A) (u t) = M.G/(π*b)*(deriv α (u t) - 2*q)
  center : v 0 = 0
  tip : u T = 0
  smooth : v T = 0
  inside : ∀ t ∈ Ico 0 T, 0 < u t

variable {M : Material} {b A σ T : ℝ} {u v : ℝ → ℝ}

theorem Band.balance (h : Band M b A σ T u v) :
    ActiveBalance u v (π*(b*A)*σ^2/(2*M.E*M.G)) T := by
  refine ⟨h.field,h.slope,h.unsaturated,?_,h.tip,h.smooth⟩
  intro t ht
  obtain ⟨hu,q,hv,eq⟩ := h.active t ht
  exact ⟨hu, hv.congr_deriv ((active_iff M h.scale
    (h.unsaturated t ⟨ht.1.le,ht.2.le⟩) σ q).mp eq)⟩

theorem Band.height (h : Band M b A σ T u v) : 1-u 0 ∈ Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr (h.unsaturated 0 ⟨le_rfl,h.span.le⟩),sub_lt_self _ (h.inside 0 ⟨le_rfl,h.span⟩)⟩

theorem Band.traction (h : Band M b A σ T u v) :
    σ = strength M b A * (1-u 0) := by
  have he := M.Epos
  have hg := M.Gpos
  have hb := h.scale
  have ha := h.coeff
  have eq := h.balance.peak h.span.le (h.inside 0 ⟨le_rfl,h.span⟩) h.center
  have hp := mul_pos (strength_pos M hb ha) h.height.1
  have sqeq : σ^2 = (strength M b A * (1-u 0))^2 := by
    rw [mul_pow, strength_sq M hb ha]
    field_simp at eq ⊢
    linarith only [eq]
  nlinarith only [sqeq, hp, h.tension]

/-- Existence for each positive partial peak; no prescribed opening or target softening. -/
theorem profile_is_band (M : Material) {b A z : ℝ}
    (hb : 0 < b) (ha : 0 < A) (hz : 0 < z) (hz1 : z < 1) :
    Band M b A (strength M b A*z) (π/2) (profile z) (deriv (profile z)) := by
  obtain ⟨hu,hv,hr,hd,ht,hs⟩ := profile_balance hz hz1.le
  refine ⟨hb,ha,(mul_pos (strength_pos M hb ha) hz).le,pi_div_two_pos,hu,hv,hr,?_,
    profile_deriv_center hz hz1.le,ht,hs,?_⟩
  · intro t h
    refine ⟨(hd t h).1,_,(hd t h).2,(active_iff M hb (profile_lt_one hz hz1.le t) _ _).mpr ?_⟩
    have he := M.Epos
    have hg := M.Gpos
    rw [mul_pow, strength_sq M hb ha,
      show π*(b*A)*(2*M.E*M.G/(π*(b*A))*z^2)/(2*M.E*M.G) = z^2 by field_simp]
  · intro t h
    have hlt : |t| < π/2 := by rw [abs_of_nonneg h.1]; exact h.2
    have hpos := (bandProfile_pos_iff hz.le hz1 t).mpr hlt
    simpa [bandProfile, hlt.le, hlt] using hpos

theorem Band.span_eq (h : Band M b A σ T u v) : T = π/2 :=
  h.balance.width h.span.le (h.inside 0 ⟨le_rfl,h.span⟩) h.center h.inside

theorem Band.excess (h : Band M b A σ T u v) {x : ℝ} (hx : x ∈ Icc 0 (b * T)) :
    1 / omega A (u (x/b)) - 1 = A * kernel (1-u 0) (x/b) := by
  have ht : x/b ∈ Icc (0 : ℝ) T :=
    ⟨div_nonneg hx.1 h.scale.le,(div_le_iff₀ h.scale).mpr (by rw [mul_comm]; exact hx.2)⟩
  have hz := h.height.1
  have hz1 := h.height.2.le
  rw [h.balance.eq_profile h.span.le (h.inside 0 ⟨le_rfl,h.span⟩) h.center ht,
    compliance h.coeff ⟨(profile_mem_Icc hz.le hz1 _).1,profile_lt_one hz hz1 _⟩]
  unfold phi kernel
  rw [profile_sq hz.le hz1,profile_alpha hz.le hz1, mul_div_assoc]

theorem Band.excess_integrable (h : Band M b A σ T u v) :
    IntervalIntegrable (fun x => 1 / omega A (u (x/b)) - 1) volume 0 (b * T) := by
  have hi := (scaled_integrable h.scale h.height.1).const_mul A
  rw [← h.span_eq] at hi
  apply hi.congr
  intro x hx
  rw [uIoc_of_le (mul_pos h.scale h.span).le] at hx
  exact (h.excess ⟨hx.1.le,hx.2⟩).symm

/-- Exact evaluation of W18 (2.25) for an arbitrary positive compliance multiplier. -/
theorem Band.jump (h : Band M b A σ T u v) :
    opening M b A σ T u = 2*M.G / strength M b A * u 0 := by
  have he := M.Epos
  have hf := strength_pos M h.scale h.coeff
  have hz := h.height.1
  have e : (∫ x in (0 : ℝ)..b*T, 1 / omega A (u (x/b)) - 1) =
      ∫ x in (0 : ℝ)..b*T, A * kernel (1-u 0) (x/b) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (mul_pos h.scale h.span).le]
    exact fun _ hx => h.excess hx
  unfold opening
  rw [e,intervalIntegral.integral_const_mul,h.span_eq,scaled_integral h.scale hz,h.traction]
  have eq := strength_sq M h.scale h.coeff
  have hb := h.scale
  have ha := h.coeff
  field_simp at eq ⊢
  linear_combination u 0 * eq

/-- W18 (2.40), with the critical stress and opening obtained from the field problem. -/
theorem linear_response {f : ℝ} (hf : 0 < f) (h : Band M b (calibrated M f b) σ T u v) :
    T = π/2 ∧ σ = f*(1-u 0) ∧ opening M b (calibrated M f b) σ T u = 2*M.G/f*u 0 ∧
    σ = f*(1-f*opening M b (calibrated M f b) σ T u/(2*M.G)) := by
  have ht := h.traction
  have hw := h.jump
  rw [strength_calibrated M hf h.scale] at ht hw
  refine ⟨h.span_eq,ht,hw,?_⟩
  have hg := M.Gpos
  rw [hw,ht]
  field_simp

end LeanPF.Wu
