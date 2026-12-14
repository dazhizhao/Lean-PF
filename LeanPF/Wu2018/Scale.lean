module

public import LeanPF.Wu2018.Response
public import LeanPF.Wu2018.Surface

/-! # Scale classification on the solution set, not on a prescribed traction law -/

@[expose] public section
namespace LeanPF.Wu
open Real Set Filter MeasureTheory
open scoped Topology

/-- Observable pairs for *all* partial, single-band solutions. -/
def Locus (M : Material) (b A σ w : ℝ) : Prop :=
  ∃ T u v, Band M b A σ T u v ∧ w = opening M b A σ T u

variable {M : Material} {b A c B σ w z : ℝ}

/-- Both inclusions matter: the ODE excludes extraneous pairs and supplies every interior pair. -/
theorem locus_iff (M : Material) (hb : 0 < b) (ha : 0 < A) :
    Locus M b A σ w ↔ ∃ z ∈ Ioo (0 : ℝ) 1,
      σ = strength M b A * z ∧ w = 2*M.G / strength M b A * (1-z) := by
  constructor
  · rintro ⟨T,u,v,h,rfl⟩
    exact ⟨1-u 0, h.height, h.traction, by rw [h.jump,sub_sub_cancel]⟩
  rintro ⟨z,hz,rfl,rfl⟩
  have h := profile_is_band M hb ha hz.1 hz.2
  exact ⟨_,_,_,h,by rw [h.jump,profile_center hz.1.le]⟩

/-- The peak is a supremum, not a positive-damage state. -/
theorem peak_sup (M : Material) (hb : 0 < b) (ha : 0 < A) :
    IsLUB {s | ∃ w, Locus M b A s w} (strength M b A) := by
  have hp := strength_pos M hb ha
  constructor
  · rintro s ⟨w,h⟩
    obtain ⟨z,hz,rfl,_⟩ := (locus_iff M hb ha).mp h
    exact (mul_lt_of_lt_one_right hp hz.2).le
  intro y hy
  by_contra! hlt
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt hlt hp)
  obtain ⟨hry,hr0⟩ := max_lt_iff.mp hr
  have h : r ∈ {s | ∃ w, Locus M b A s w} := by
    refine ⟨_,(locus_iff M hb ha).mpr ⟨r / strength M b A,
      ⟨div_pos hr0 hp,(div_lt_one hp).mpr hr'⟩,?_,rfl⟩⟩
    field_simp
  exact (not_le.mpr hry) (hy h)

/-- Necessary and sufficient condition for equality of unparametrized open graphs. -/
theorem locus_scale_iff (M : Material) (hb : 0 < b) (hc : 0 < c)
    (ha : 0 < A) (hB : 0 < B) :
    (∀ σ w, Locus M b A σ w ↔ Locus M c B σ w) ↔ b*A = c*B := by
  rw [← strength_iff M hb hc ha hB]
  constructor
  · intro h
    have S : {s | ∃ w, Locus M b A s w} = {s | ∃ w, Locus M c B s w} := by
      ext s
      simp only [Set.mem_ofPred_eq, h]
    have hp := peak_sup M hb ha
    rw [S] at hp
    exact hp.unique (peak_sup M hc hB)
  intro h σ w
  rw [locus_iff M hb ha,locus_iff M hc hB,h]

/-- The entire area is invariant even for an uncalibrated positive multiplier. -/
theorem fracture_work (M : Material) (hb : 0 < b) (ha : 0 < A) :
    let F := strength M b A
    IntervalIntegrable (fun w => F*(1-F*w/(2*M.G))) volume 0 (2*M.G/F) ∧
    (∫ w in (0 : ℝ)..2*M.G/F, F*(1-F*w/(2*M.G))) = M.G := by
  have hf := strength_pos M hb ha
  constructor
  · exact (show Continuous (fun w : ℝ =>
      strength M b A*(1-strength M b A*w/(2*M.G))) by fun_prop).intervalIntegrable _ _
  · have h := surface_work_split hf M.Gpos le_rfl zero_le_one
    rw [surface_integral le_rfl zero_le_one] at h
    simpa using h

/-- The physical opening is a product with a singular integral. Only its limit is used. -/
theorem jump_limit (M : Material) (hb : 0 < b) (ha : 0 < A) :
    Tendsto (fun z => opening M b A (strength M b A*z) (π/2) (profile z))
      (𝓝[>] 0) (𝓝 (2*M.G / strength M b A)) := by
  have hlim : Tendsto (fun z : ℝ => 2*M.G / strength M b A * (1-z))
      (𝓝[>] 0) (𝓝 (2*M.G / strength M b A)) := by
    simpa using (show Continuous (fun z : ℝ => 2*M.G / strength M b A * (1-z))
      by fun_prop).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with z h
  obtain ⟨hz,h1⟩ := h
  rw [(profile_is_band M hb ha hz h1).jump, profile_center (le_of_lt hz)]

/-- A stress-independent fracture energy does not identify the stress scale. -/
theorem energy_not_peak (M : Material) :
    strength M 1 1 ≠ strength M 2 1 := by
  rw [Ne, strength_iff M (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- A nonempty physical instance: E=G=f=1 and b=1/π, with positive partial damage. -/
theorem witness :
    let M : Material := ⟨1,1,one_pos,one_pos⟩
    Band M (1/π) (calibrated M 1 (1/π)) (1/2) (π/2)
      (profile (1/2)) (deriv (profile (1/2))) := by
  intro M
  have hb : 0 < 1/π := by positivity
  have h := profile_is_band M hb (calibrated_pos M one_pos hb)
    (show (0 : ℝ) < 1/2 by norm_num) (by norm_num)
  rwa [strength_calibrated M one_pos hb,one_mul] at h

end LeanPF.Wu
