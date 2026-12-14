module

public import LeanPF.Gamma.Window
public import LeanPF.Gamma.WindowProfile
public import LeanPF.Gamma.WindowLaw
public import LeanPF.Gamma.WindowBreak

/-! Actual minimum on the compressed partial branch and sharp endpoint-sequence bounds. -/

@[expose] public section
namespace LeanPF.Gamma
open Real Set MeasureTheory Filter
open scoped ENNReal Topology

def WindowTest (R s : ℝ) (u v : ℝ → ℝ) : Prop :=
  Admissible (-R) R u v ∧ v (-R) = 1 ∧ v R = 1 ∧ u R - u (-R) = s

noncomputable def windowCost (R k : ℝ) (u v : ℝ → ℝ) :=
  ∫ t in -R..R, windowDensity k u v t

variable {R B k : ℝ}

/-- Exact minimization at finite k=1-b/A. Both fields vary independently. -/
theorem confined_minimum (hR : 0 < R) (hB : R < B) (hπ : B < π / 2)
    (hk : 0 < k) (h1 : k < 1) :
    IsLeast {r | ∃ u v, WindowTest R (2*B - 2*R*k*turn (2*R) (2*B)) u v ∧
      windowCost R k u v = r}
      (2*R*(1-k*turn (2*R) (2*B)^2) + 2*(cos (2*R)-cos (2*B))/sin (2*R)) := by
  have he : turn (2*R) (2*B) = Window.p R B := (Window.p_eq R B).symm
  rw [he]
  obtain ⟨h,hl,hr,hu,hq⟩ := Window.attains hR hB hπ hk h1
  refine ⟨⟨_,_,⟨h,hl,hr,hu⟩,hq⟩,?_⟩
  rintro _ ⟨u,v,⟨ha,ha₁,ha₂,hend⟩,rfl⟩
  have lo := window_candidate ha (by linarith) (by linarith) hk h1 ha₁ ha₂
    (β := 2*B) (p := Window.p R B) (by rw [hend]; ring)
  rw [show R - -R = 2*R by ring] at lo
  exact lo

/-- Liminf for every confined competitor with prescribed limiting angular jump. -/
theorem confined_lower {k : ℕ → ℝ} {u v : ℕ → ℝ → ℝ}
    (hR : 0 < R) (hT : R < π / 2) (β : ℝ)
    (h : ∀ n, Admissible (-R) R (u n) (v n))
    (hk : ∀ n, k n ∈ Ioo (0 : ℝ) 1) (ht : Tendsto k atTop (𝓝 1))
    (hl : ∀ n, v n (-R) = 1) (hr : ∀ n, v n R = 1)
    (hu : Tendsto (fun n => u n R - u n (-R)) atTop (𝓝 (π * separation (2 * R) β))) :
    ENNReal.ofReal (π * confined (2*R) β) ≤
      liminf (fun n => ENNReal.ofReal (windowCost R (k n) (u n) (v n))) atTop := by
  have h₀ := window_liminf (by linarith) (by linarith) h hk ht hl hr hu (turn (2*R) β)
  have h₁ : π * separation (2*R) β + 2*R*turn (2*R) β = β := by
    unfold separation
    rw [mul_div_cancel₀ _ pi_ne_zero]
    ring
  rw [show R - -R = 2*R by ring,h₁] at h₀
  rw [confined,mul_div_cancel₀ _ pi_ne_zero]
  exact h₀

/-- Explicit recovery with both end displacements and energies converging. -/
theorem confined_recovery (hR : 0 < R) (hB : R < B) (hπ : B < π / 2)
    {k : ℕ → ℝ} (hk : ∀ n, k n ∈ Ioo (0 : ℝ) 1) (ht : Tendsto k atTop (𝓝 1)) :
    ∃ u v : ℕ → ℝ → ℝ,
      (∀ n, Admissible (-R) R (u n) (v n) ∧ v n (-R) = 1 ∧ v n R = 1) ∧
      Tendsto (fun n => u n R - u n (-R)) atTop (𝓝 (π * separation (2*R) (2*B))) ∧
      Tendsto (fun n => windowCost R (k n) (u n) (v n)) atTop (𝓝 (π*confined (2*R) (2*B))) := by
  have ha := fun n => Window.attains hR hB hπ (hk n).1 (hk n).2
  refine ⟨fun n => Window.u R B (k n), fun _ => Window.v R B,fun n =>
    ⟨(ha n).1,(ha n).2.1,(ha n).2.2.1⟩,?_,?_⟩
  · have he := (((ht.const_mul (2*R)).mul_const (Window.p R B)).const_sub (2*B))
    rw [separation,mul_div_cancel₀ _ pi_ne_zero,turn,← Window.p_eq]
    rw [mul_one] at he
    exact he.congr (fun n => (ha n).2.2.2.1.symm)
  · have he := (((ht.mul_const (Window.p R B ^ 2)).const_sub 1).const_mul (2*R)).add_const
      (2*(cos (2*R)-cos (2*B))/sin (2*R))
    rw [confined,mul_div_cancel₀ _ pi_ne_zero,turn,← Window.p_eq]
    rw [one_mul] at he
    exact he.congr (fun n => (ha n).2.2.2.2.symm)

/-- At and above the critical jump, only the infimum is asserted. -/
theorem confined_saturated (hR : 0 < R) (hπ : R < π / 2)
    (hk : 0 < k) (h1 : k < 1) {s : ℝ} (hs : π ≤ s) :
    IsGLB {r | ∃ u v, WindowTest R s u v ∧ windowCost R k u v = r}
      (2*R+2*(cos (2*R)+1)/sin (2*R)) := by
  constructor
  · rintro _ ⟨u,v,⟨ha,hl,hr,hu⟩,rfl⟩
    have hp := pi_pos.trans_le hs
    obtain ⟨h,hc⟩ := window_shrink ha (by linarith) hk h1
      (show π/s ∈ Icc (0:ℝ) 1 from ⟨by positivity,(div_le_one hp).mpr hs⟩)
    have hw := window_bound h (by linarith) (by linarith) hk h1 hl hr 0
    rw [← mul_sub,hu,div_mul_cancel₀ _ hp.ne',show R - -R = 2*R by ring] at hw
    simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero,
      mul_one,add_zero,cos_pi,sub_neg_eq_add] at hw
    exact hw.trans hc
  · intro r hr
    by_contra! h
    obtain ⟨u,v,ha,hl,hd,hu,ht⟩ := window_break hR hπ hk h1 s (half_pos (sub_pos.mpr h))
    have hq := hr (show windowCost R k u v ∈
      {x | ∃ u v, WindowTest R s u v ∧ windowCost R k u v = x} from
      ⟨u,v,⟨ha,hl,hd,hu⟩,rfl⟩)
    unfold windowCost at hq
    linarith

end LeanPF.Gamma
