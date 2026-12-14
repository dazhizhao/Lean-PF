module

public import LeanPF.Gamma.Convergence
public import LeanPF.Gamma.Envelopes
public import LeanPF.Gamma.Identify
public import LeanPF.Gamma.Distortion

/-! Complete scaling classification on an interval of arbitrary positive length.
No external convergence theorem is a premise. Compactification uses ENNReal. -/

@[expose] public section
namespace LeanPF.Gamma
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

variable {L E G A : ℝ} {b α : ℕ → ℝ}

theorem scaled_convergence (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hb : ∀ n, 0 < b n) (hp : ∀ n, 0 < α n)
    (ht : Tendsto b atTop (𝓝 0)) {c : ℝ≥0∞}
    (ha : Tendsto (fun n => ENNReal.ofReal (α n)) atTop (𝓝 c)) :
    Converges (fun n => phase (L := L) E G (b n) (α n)) (family E G c) := by
  by_cases hc : c = ∞
  · subst c
    exact vanishing_convergence hL hE hG hb hp ht (ENNReal.tendsto_ofReal_nhds_top.mp ha)
  have hm : Tendsto α atTop (𝓝 c.toReal) := by
    apply ((ENNReal.tendsto_toReal hc).comp ha).congr
    exact fun n => ENNReal.toReal_ofReal (hp n).le
  by_cases hz : c = 0
  · subst c
    rw [ENNReal.toReal_zero] at hm
    exact brittle_convergence hL hE hG hb hp ht hm
  have he : family (L := L) E G c = target E G c.toReal := by
    ext p
    rw [family,ite_eq_right hc,ite_eq_right hz]
  rw [he]
  exact positive_convergence hL hE hG (ENNReal.toReal_pos hz hc) hb hp ht hm

theorem scale_compatible (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hb : ∀ n, 0 < b n) (hp : ∀ n, 0 < α n) (ht : Tendsto b atTop (𝓝 0)) :
    Compatible (fun n => phase (L := L) E G (b n) (α n)) (family E G)
      (fun n => ENNReal.ofReal (α n)) := by
  intro ψ hψ c hc
  exact scaled_convergence hL hE hG (fun n => hb (ψ n)) (fun n => hp (ψ n)) (ht.comp hψ) hc

/-- A prescribed Γ-limit exists precisely for one extended-real limit of b*a₀. -/
theorem classification (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hb : ∀ n, 0 < b n) (hp : ∀ n, 0 < α n) (ht : Tendsto b atTop (𝓝 0))
    (R : State L → ℝ≥0∞) :
    Converges (fun n => phase E G (b n) (α n)) R ↔
      ∃ c : ℝ≥0∞, Tendsto (fun n => ENNReal.ofReal (α n)) atTop (𝓝 c) ∧ R = family E G c :=
  (scale_compatible hL hE hG hb hp ht).converges_iff (family_injective hL hE hG) R

/-- Wu's prescribed finite positive strength. A varying coefficient is permitted. -/
theorem prescribed_iff (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) {f : ℝ} (hf : 0 < f)
    {a₀ : ℕ → ℝ} (hb : ∀ n, 0 < b n) (hp : ∀ n, 0 < a₀ n) (ht : Tendsto b atTop (𝓝 0)) :
    Converges (fun n => phase (L := L) E G (b n) (b n * a₀ n))
        (target E G (2*E*G/(π*f^2))) ↔
      Tendsto (fun n => b n * a₀ n) atTop (𝓝 (2*E*G/(π*f^2))) := by
  let c := 2*E*G/(π*f^2)
  have hc : 0 < c := by unfold c; positivity
  have hα := fun n => mul_pos (hb n) (hp n)
  refine ⟨?_,positive_convergence hL hE hG hc hb hα ht⟩
  intro h
  obtain ⟨d,ha,hd⟩ := (classification hL hE hG hb hα ht _).mp h
  have eq : family (L := L) E G (ENNReal.ofReal c) = family E G d :=
    (funext (family_finite hc)).trans hd
  have he := family_injective hL hE hG eq
  subst d
  have hk := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp ha
  rw [ENNReal.toReal_ofReal hc.le] at hk
  exact hk.congr (fun n => ENNReal.toReal_ofReal (hα n).le)

theorem cluster_classification (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hb : ∀ n, 0 < b n) (hp : ∀ n, 0 < α n) (ht : Tendsto b atTop (𝓝 0))
    (R : State L → ℝ≥0∞) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Converges (fun n => phase E G (b (φ n)) (α (φ n))) R) ↔
      ∃ c, MapClusterPt c atTop (fun n => ENNReal.ofReal (α n)) ∧ R = family E G c :=
  (scale_compatible hL hE hG hb hp ht).cluster_iff (family_injective hL hE hG) R

/-- The lower and upper Γ-envelopes exchange the roles of the parameter extrema. -/
theorem oscillation (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hb : ∀ n, 0 < b n) (hp : ∀ n, 0 < α n) (ht : Tendsto b atTop (𝓝 0)) :
    gammaLower (fun n => phase (L := L) E G (b n) (α n)) =
      family E G (limsup (fun n => ENNReal.ofReal (α n)) atTop) ∧
    gammaUpper (fun n => phase (L := L) E G (b n) (α n)) =
      family E G (liminf (fun n => ENNReal.ofReal (α n)) atTop) := by
  have h := scale_compatible hL hE hG hb hp ht
  exact ⟨h.lower_eq (family_antitone hE hG),h.upper_eq (family_antitone hE hG)⟩

end LeanPF.Gamma
