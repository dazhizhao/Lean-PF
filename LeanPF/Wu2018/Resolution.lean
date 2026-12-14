module

public import LeanPF.Wu2018.Endpoint

/-! # Necessary mesh resolution near complete fracture
A discrete angular defect bounds from below the loss induced by the central cell.
Only exact integration of the interpolated profile at prescribed traction is considered.
-/

@[expose] public section
namespace LeanPF.Wu
open Real Filter Set
open scoped Topology

/-- Polar angle of the point (z cos t, sin t) on the quarter ellipse.
The arcsine representation also applies at the right endpoint. -/
noncomputable def polar (z t : ℝ) := arcsin (sin t * invY z t)

theorem polar_coordinates {z t : ℝ} (hz : 0 < z) (ht : t ∈ Icc 0 (π / 2)) :
    polar z t ∈ Icc 0 (π / 2) ∧ sin (polar z t) = sin t * invY z t ∧
      cos (polar z t) = z * cos t * invY z t := by
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
  have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1,pi_pos],ht.2⟩
  have hi : 0 ≤ invY z t := one_div_nonneg.mpr (Real.sqrt_nonneg _)
  have h := mul_nonneg hs hi
  have unit : (sin t * invY z t)^2 + (z * cos t * invY z t)^2 = 1 := by
    have hd := opening_denom_pos z t hz
    unfold invY
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hd.le]
    field_simp
    linarith [sin_sq_add_cos_sq t]
  have h1 : sin t * invY z t ≤ 1 := by nlinarith [sq_nonneg (z*cos t*invY z t)]
  refine ⟨⟨arcsin_nonneg.mpr h, arcsin_le_pi_div_two _⟩,
    sin_arcsin (by linarith) h1, ?_⟩
  rw [polar,cos_arcsin,show 1 - (sin t * invY z t)^2 = (z*cos t*invY z t)^2 by linarith]
  exact Real.sqrt_sq (by positivity)

theorem end_node {N : ℕ} (hn : 0 < N) : node N N = π/2 := by
  unfold node mesh
  field_simp

theorem grid_point {N i : ℕ} (hn : 0 < N) (hi : i ≤ N) :
    node N i ∈ Icc 0 (π / 2) := by
  have hm : 0 < mesh N := div_pos pi_div_two_pos (by positivity)
  refine ⟨mul_nonneg (Nat.cast_nonneg i) hm.le, ?_⟩
  rw [← end_node hn]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hm.le

theorem sine_increment {z : ℝ} {N i : ℕ} (hz : 0 < z) (hi : i < N) :
    let δ := polar z (node N (i+1)) - polar z (node N i)
    0 ≤ δ ∧ sin δ = sin (mesh N) * (cell N i z + z) := by
  have hn := (Nat.zero_le i).trans_lt hi
  have ha := polar_coordinates hz (grid_point hn hi.le)
  have hb := polar_coordinates hz (grid_point hn hi)
  have hH : mesh N ∈ Icc 0 (π / 2) := by
    simpa [node] using grid_point (i := 1) hn hn
  have hs : 0 ≤ sin (mesh N) :=
    sin_nonneg_of_nonneg_of_le_pi hH.1 (by linarith [hH.2,pi_pos])
  let δ := polar z (node N (i+1)) - polar z (node N i)
  have he : sin δ = sin (mesh N) * (cell N i z + z) := by
    rw [show δ = _ - _ from rfl, sin_sub, hb.2.1, ha.2.2, hb.2.2, ha.2.1, cell]
    have diff : sin (mesh N) = sin (node N (i+1) - node N i) :=
      congrArg sin (by unfold node; push_cast; ring)
    rw [diff, sin_sub]
    ring
  refine ⟨?_, he⟩
  change 0 ≤ δ
  have hp : 0 ≤ sin δ := by
    rw [he,cell,show z * (invY z (node N i)*invY z (node N (i+1)) - 1) + z =
      z * invY z (node N i)*invY z (node N (i+1)) by ring]
    unfold invY
    positivity
  by_contra! h
  have lt : -δ < π := by unfold δ; linarith [ha.1.2, hb.1.1, pi_pos]
  have hbad := sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) lt
  rw [sin_neg] at hbad
  linarith

/-- The angular deficit of just the first cell bounds the global deficit below. -/
theorem central_defect {z : ℝ} {N : ℕ} (hz : 0 < z) (hn : 0 < N) :
    polar z (mesh N) - sin (polar z (mesh N)) ≤
      π/2 - (N : ℝ) * sin (mesh N) * (sampled N z + z) := by
  let θ := fun i => polar z (node N i)
  let δ := fun i => θ (i+1) - θ i
  have h0 : θ 0 = 0 := by simp [θ, polar, node]
  have hT : θ N = π/2 := by simp [θ,polar,end_node hn,invY]
  have hsum : ∑ i ∈ Finset.range N, δ i = π/2 := by
    rw [show (∑ i ∈ Finset.range N, δ i) = θ N - θ 0 from Finset.sum_range_sub θ N,
        h0,hT,sub_zero]
  have hs : (∑ i ∈ Finset.range N, sin (δ i)) =
      (N : ℝ) * sin (mesh N) * (sampled N z + z) := by
    calc
      _ = ∑ i ∈ Finset.range N, sin (mesh N) * (cell N i z + z) :=
        Finset.sum_congr rfl (fun _ hi => (sine_increment hz (Finset.mem_range.mp hi)).2)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, sampled]
        field_simp
  have h := Finset.single_le_sum (f := fun i => δ i - sin (δ i))
    (fun i hi => sub_nonneg.mpr (Real.sin_le (sine_increment hz (Finset.mem_range.mp hi)).1))
    (Finset.mem_range.mpr hn)
  rw [Finset.sum_sub_distrib,hsum,hs,show δ 0 = polar z (mesh N) by
    rw [show δ 0 = θ 1 - θ 0 from rfl,h0,sub_zero]; simp [θ,node]] at h
  exact h

/-- If Nz is bounded, the angular deficit is bounded away from zero,
with no requirement that the size of the mesh be fixed. -/
theorem unresolved_defect {z C : ℝ} {N : ℕ} (hz : 0 < z) (hn : 0 < N)
    (hc : 0 < C) (hb : (N : ℝ) * z ≤ C) :
    1 / (1+C) - sin (1 / (1+C)) ≤ π/2 - (N : ℝ)*sin (mesh N)*(sampled N z + z) := by
  have hH : mesh N ∈ Icc 0 (π / 2) := by simpa [node] using grid_point (i := 1) hn hn
  have hs := Real.mul_le_sin hH.1 hH.2
  rw [show 2/π * mesh N = 1/(N:ℝ) by unfold mesh; field_simp] at hs
  have hN : 0 < (N : ℝ) := by exact_mod_cast hn
  have hsn := (div_le_iff₀ hN).mp hs
  have hs0 : 0 < sin (mesh N) := (one_div_pos.mpr hN).trans_le hs
  have hzC : z ≤ C * sin (mesh N) := by
    nlinarith [mul_le_mul_of_nonneg_right hb hs0.le, mul_le_mul_of_nonneg_right hsn hz.le]
  have hd : √(1-(1-z^2)*cos (mesh N)^2) ≤ sin (mesh N) + z := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have bound : cos (mesh N)^2 ≤ 1 := by
      linarith [Real.sin_sq_add_cos_sq (mesh N), sq_nonneg (sin (mesh N))]
    nlinarith [mul_le_mul_of_nonneg_left bound (sq_nonneg z), mul_pos hs0 hz,
      Real.sin_sq_add_cos_sq (mesh N)]
  have coords := polar_coordinates hz hH
  have hy : 1 / (1+C) ≤ polar z (mesh N) := by
    apply le_trans _ (Real.sin_le coords.1.1)
    rw [coords.2.1,invY,← mul_div_assoc,mul_one]
    rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (opening_denom_pos z _ hz))]
    linarith
  have h := (le_abs_self _).trans
    (Real.abs_sin_sub_sin_le (polar z (mesh N)) (1/(1+C)))
  rw [abs_of_nonneg (sub_nonneg.mpr hy)] at h
  exact le_trans (by linarith) (central_defect hz hn)

/-- Necessity of resolving the central layer, for every sequence approaching failure. -/
theorem resolution_necessary {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝[>] 0))
    (hw : Tendsto (fun n : ℕ => sampled n (z n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (n : ℝ) * z n) atTop atTop := by
  have hs : Tendsto (fun n : ℕ => (n : ℝ)*sin (mesh n)) atTop (𝓝 (π / 2)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div endpoint_refinement (by positivity)
    simpa only [Pi.div_def,one_div,inv_inv,inv_div] using h
  have hd := (tendsto_const_nhds (x := π/2)).sub
    (hs.mul (hw.add (hz.mono_right nhdsWithin_le_nhds)))
  rw [add_zero,mul_one,sub_self] at hd
  refine tendsto_atTop.2 fun c => ?_
  let C := max c 1
  have hc : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hgap : 0 < 1/(1+C)-sin (1/(1+C)) :=
    sub_pos.mpr (Real.sin_lt (by positivity))
  filter_upwards [hd.eventually (gt_mem_nhds hgap), eventually_gt_atTop (0 : ℕ),
    hz.eventually self_mem_nhdsWithin] with n h hn hp
  change 0 < z n at hp
  apply (le_max_left c 1).trans
  exact le_of_not_gt (fun hlt => (unresolved_defect hp hn hc hlt.le).not_gt h)

/-- Sharp joint resolution criterion for the exact P1 opening at prescribed traction. -/
theorem resolution_iff {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝[>] 0)) :
    Tendsto (fun n : ℕ => sampled n (z n)) atTop (𝓝 1) ↔
    Tendsto (fun n : ℕ => (n : ℝ) * z n) atTop atTop :=
  ⟨resolution_necessary hz, joint_refinement hz⟩

end LeanPF.Wu
