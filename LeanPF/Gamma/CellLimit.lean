module

public import LeanPF.Gamma.Cell
public import LeanPF.Gamma.Bulk

/-!
# Refined partitions and the two small-interval limits

The normalized surface and bulk densities are recovered with explicit errors.
The subadditive cell estimate makes partition sums increase under refinement.
-/

@[expose] public section
namespace LeanPF.Gamma

open Set Filter Real
open scoped Topology

theorem surface_subadditive {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    surface (s + t) ≤ surface s + surface t := by
  rcases le_total 1 s with h|h
  · rw [surface_saturated h]
    exact (surface_le_one _).trans (le_add_of_nonneg_right (surface_nonneg ht))
  rcases le_total 1 t with k|k
  · rw [surface_saturated k]
    exact (surface_le_one _).trans (le_add_of_nonneg_left (surface_nonneg hs))
  rw [surface_quadratic h,surface_quadratic k]
  rcases le_total (s + t) 1 with j|j
  · rw [surface_quadratic j]
    nlinarith
  rw [surface_saturated j]
  nlinarith

private theorem elastic_subadditive {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (x y : ℝ) :
    (x + y) ^ 2 / (l + m) ≤ x ^ 2 / l + y ^ 2 / m := by
  have h := add_pos hl hm
  field_simp
  linarith only [sq_nonneg (m * x - l * y)]

theorem cost_subadditive {l m s t : ℝ} (hl : 0 < l) (hm : 0 < m) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cost (l + m) (s + t) ≤ cost l s + cost m t := by
  obtain ⟨hw,he⟩ := opening_optimal hl hs
  obtain ⟨hz,hf⟩ := opening_optimal hm ht
  refine (cost_le_split (add_pos hl hm) (add_nonneg hs ht) (add_nonneg hw.1 hz.1)).trans ?_
  rw [show s + t - (opening l s + opening m t) = (s - opening l s) + (t - opening m t) by ring]
  exact (add_le_add (elastic_subadditive hl hm _ _) (surface_subadditive hw.1 hz.1)).trans
    (by linarith only [he,hf])

theorem cost_refine {l m x y z : ℝ} (hl : 0 < l) (hm : 0 < m) :
    cost (l + m) |z - x| ≤ cost l |y - x| + cost m |z - y| :=
  (cost_mono (add_pos hl hm) (abs_nonneg _)
    (show |z - x| ≤ |y - x| + |z - y| by
      rw [add_comm]
      exact abs_sub_le _ _ _)).trans (cost_subadditive hl hm (abs_nonneg _) (abs_nonneg _))

theorem cost_surface_error {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) :
    0 ≤ surface s - cost l s ∧ surface s - cost l s ≤ l := by
  obtain ⟨hw,he⟩ := opening_optimal hl hs
  have hsq : 2 * (s - opening l s) ≤ (s - opening l s) ^ 2 / l + l := by
    field_simp
    linarith only [sq_nonneg (s - opening l s - l)]
  exact ⟨sub_nonneg.mpr (by simpa using cost_le_split hl hs hs),
    by linarith only [he,hsq,surface_increment hw.1 hw.2]⟩

theorem cost_surface_limit {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun l : ℝ => cost l s) (𝓝[>] 0) (𝓝 (surface s)) := by
  have h : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ h
  filter_upwards [self_mem_nhdsWithin] with l hl
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (cost_surface_error hl hs).1]
  exact (cost_surface_error hl hs).2

theorem cost_bulk_error {l p : ℝ} (hl : 0 < l) (hl1 : l < 1) (hp : 0 ≤ p) (hs : p * l < 1) :
    cost l (p * l) / l =
      bulk 2 2 p - l * (max (p - 1) 0) ^ 2 / (1 - l) := by
  have hd := sub_pos.mpr hl1
  rw [cost, ite_eq_left hl1,bulk, abs_of_nonneg hp,show (2 : ℝ) / 2 = 1 by norm_num]
  rcases le_or_gt p 1 with h|h
  · have hs' : p * l ≤ l := by nlinarith
    rw [ite_eq_left hs',ite_eq_left h,max_eq_right (sub_nonpos.mpr h)]
    field_simp
    ring
  have hs' : l < p * l := by nlinarith
  rw [ite_eq_right hs'.not_ge,ite_eq_left hs,ite_eq_right h.not_ge,
    max_eq_left (sub_nonneg.mpr h.le)]
  field_simp
  ring

theorem cost_bulk_limit {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun l : ℝ => cost l (p * l) / l) (𝓝[>] 0) (𝓝 (bulk 2 2 p)) := by
  have h : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := (tendsto_const_nhds (x := bulk 2 2 p)).sub
    ((h.mul_const (max (p - 1) 0 ^ 2)).div (h.const_sub 1) (by norm_num))
  simp only [zero_mul,sub_zero,zero_div] at hh
  apply hh.congr'
  have h' := h.const_mul p
  rw [mul_zero] at h'
  filter_upwards [self_mem_nhdsWithin, h.eventually (gt_mem_nhds zero_lt_one),
    h'.eventually (gt_mem_nhds zero_lt_one)] with l hl hl1 hs
  exact (cost_bulk_error hl hl1 hp hs).symm

theorem cost_bulk_limit_signed (p : ℝ) :
    Tendsto (fun l : ℝ => cost l |p * l| / l) (𝓝[>] 0) (𝓝 (bulk 2 2 p)) := by
  have h := cost_bulk_limit (abs_nonneg p)
  rw [show bulk 2 2 |p| = bulk 2 2 p by simp [bulk]] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with l hl
  rw [abs_mul, abs_of_pos (show 0 < l from hl)]

theorem surface_units {G f : ℝ} (hG : 0 < G) (hf : 0 < f) (w : ℝ) :
    G * surface (f * w / (2 * G)) = cohesive G f w := by
  have he : f * w / (2 * G) ≤ 1 ↔ w ≤ 2 * G / f := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * G),le_div_iff₀ hf,one_mul,mul_comm f]
  unfold cohesive
  split
  next h =>
    rw [surface_quadratic (he.mpr h)]
    field_simp
    ring
  next h => rw [surface_saturated (le_of_not_ge (mt he.mp h)),mul_one]

theorem bulk_units {E G A f : ℝ} (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hf : 0 < f) (h : f ^ 2 = 2 * E * G / (π * A)) (e : ℝ) :
    G / (π * A) * bulk 2 2 (E * |e| / f) = bulk E f e := by
  have hp : 0 ≤ E * |e| / f := by positivity
  have he : E * |e| / f ≤ 1 ↔ |e| ≤ f / E := by
    rw [div_le_iff₀ hf,le_div_iff₀ hE,one_mul,mul_comm E]
  have hπ := Real.pi_pos
  have hnorm : G / (π * A) = f ^ 2 / (2 * E) := by rw [h]; field_simp
  rw [hnorm,bulk,bulk,abs_of_nonneg hp,show (2 : ℝ) / 2 = 1 by norm_num]
  simp only [he]
  split
  · rw [div_pow,mul_pow,sq_abs]
    field_simp
  · field_simp

private theorem scaledLength {A : ℝ} (hA : 0 < A) :
    Tendsto (fun L : ℝ => L / (π * A)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hπ := Real.pi_pos
  have h : Tendsto (fun L : ℝ => L) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using h.div_const (π * A),?_⟩
  filter_upwards [self_mem_nhdsWithin] with L hL
  exact div_pos hL (mul_pos hπ hA)

theorem physical_surface_limit {G A f : ℝ} (hG : 0 < G) (hA : 0 < A)
    (hf : 0 < f) (w : ℝ) :
    Tendsto (fun L : ℝ => G * cost (L / (π * A)) (f * |w| / (2 * G)))
      (𝓝[>] 0) (𝓝 (cohesive G f |w|)) := by
  rw [← surface_units hG hf]
  exact ((cost_surface_limit (s := f * |w| / (2 * G)) (by positivity)).comp
    (scaledLength hA)).const_mul G

theorem physical_bulk_limit {E G A f : ℝ} (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    (hf : 0 < f) (h : f ^ 2 = 2 * E * G / (π * A)) (e : ℝ) :
    Tendsto (fun L : ℝ => G * cost (L / (π * A)) (f * |e * L| / (2 * G)) / L)
      (𝓝[>] 0) (𝓝 (bulk E f e)) := by
  have hπ := Real.pi_pos
  rw [← bulk_units hE hG hA hf h]
  apply (((cost_bulk_limit (p := E * |e| / f) (by positivity)).comp
    (scaledLength hA)).const_mul (G / (π * A))).congr'
  filter_upwards [self_mem_nhdsWithin] with L hL
  have hL' : 0 < L := hL
  have he : f * |e * L| / (2 * G) = E * |e| / f * (L / (π * A)) := by
    rw [abs_mul, abs_of_pos hL']
    field_simp
    rw [h]
    field_simp
  simp only [Function.comp_apply,he]
  field_simp

end LeanPF.Gamma
