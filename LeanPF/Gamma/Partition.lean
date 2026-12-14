module

public import LeanPF.Gamma.Compact
public import LeanPF.Gamma.CellBound

/-! Essential partitions. Endpoints are chosen inside the rod; the infimum over
conull sets removes arbitrary values of the canonical L¹ representative. -/

@[expose] public section
namespace LeanPF.Gamma
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable def strength (E G A : ℝ) := √(2*E*G/(π*A))
noncomputable def fee (E G A a d U V : ℝ) :=
  G * cost ((d-a)/(π*A)) (strength E G A * |V-U|/(2*G))

structure Grid (L : ℝ) (S : Set ℝ) where
  n : ℕ
  x : ℕ → ℝ
  inside : ∀ i ≤ n, x i ∈ Ioo 0 L
  good : ∀ i ≤ n, x i ∈ S
  step : ∀ i < n, x i < x (i+1)

variable {L E G b A : ℝ} {S : Set ℝ}

noncomputable def Grid.bill (P : Grid L S) (E G A : ℝ) (u : ℝ → ℝ) :=
  ∑ i ∈ Finset.range P.n, fee E G A (P.x i) (P.x (i+1)) (u (P.x i)) (u (P.x (i+1)))

noncomputable def variationCost (L E G A : ℝ) (u : ℝ → ℝ) (S : Set ℝ) : ℝ≥0∞ :=
  ⨆ P : Grid L S, ENNReal.ofReal (P.bill E G A u)

noncomputable def partition (E G A : ℝ) (u : Field L) : ℝ≥0∞ :=
  ⨅ S : {S : Set ℝ // ∀ᵐ t ∂rod L, t ∈ S}, variationCost L E G A u S.val

open Classical in
noncomputable def target (E G A : ℝ) (p : State L) : ℝ≥0∞ :=
  if ∀ᵐ t ∂rod L, p.2 t = 1 then partition E G A p.1 else ∞

theorem fee_nonneg (hE : 0 < E) (hG : 0 < G) (hA : 0 < A) {a d : ℝ} (had : a < d)
    (U V : ℝ) : 0 ≤ fee E G A a d U V := by
  unfold fee strength
  exact mul_nonneg hG.le (cost_nonneg (div_pos (sub_pos.mpr had) (by positivity)) (by positivity))

theorem fee_limit {a d : ℝ} (had : a < d) (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    {α u v : ℕ → ℝ} {U V : ℝ} (ha : Tendsto α atTop (𝓝 A)) (hu : Tendsto u atTop (𝓝 U))
    (hv : Tendsto v atTop (𝓝 V)) :
    Tendsto (fun n => fee E G (α n) a d (u n) (v n)) atTop (𝓝 (fee E G A a d U V)) := by
  have hm := ha.const_mul π
  have hl := (tendsto_const_nhds (x := d-a)).div hm (by positivity)
  have hf := ((tendsto_const_nhds (x := 2*E*G)).div hm (by positivity)).sqrt
  have hs := (hf.mul (hv.sub hu).abs).div_const (2*G)
  exact (cost_tendsto (div_pos (sub_pos.mpr had) (by positivity)) (by positivity)
    hl hs (.of_forall fun n => by positivity)).const_mul G

theorem Grid.sum_le (P : Grid L S) (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hb : 0 < b) (hA : 0 < A) {w : Pair} (hw : Admissible 0 L w.1 w.2) :
    ∑ i ∈ Finset.range P.n, (fee E G A (P.x i) (P.x (i+1)) (w.1 (P.x i))
      (w.1 (P.x (i+1))) - 2*G/π*(2-w.2 (P.x i)-w.2 (P.x (i+1)))) ≤ raw L E G b A w := by
  have hi := hw.integrable hL hb hA E G
  have hs (i) (h : i < P.n) : uIcc (P.x i) (P.x (i+1)) ⊆ uIcc 0 L := by
    rw [uIcc_of_le (P.step i h).le,uIcc_of_le hL.le]
    exact Icc_subset_Icc (P.inside i h.le).1.le (P.inside (i+1) h).2.le
  have hr (i) (h : i < P.n) : Admissible (P.x i) (P.x (i+1)) w.1 w.2 := by
    have hd := hs i h
    refine ⟨?_,hw.acU.mono hd,hw.acV.mono hd,hw.sqU.mono_set hd,hw.sqV.mono_set hd⟩
    rw [uIcc_of_le (P.step i h).le,uIcc_of_le hL.le] at hd
    exact fun t ht => hw.range t (hd ht)
  refine le_trans (Finset.sum_le_sum (g := fun i =>
    ∫ t in P.x i..P.x (i+1), density E G b A w.1 w.2 t) fun i hi =>
      (hr i (Finset.mem_range.mp hi)).cell_bound hE hG hb hA (P.step i (Finset.mem_range.mp hi))) ?_
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun i h => hi.mono_set (hs i h))]
  have ht : ∀ i ≤ P.n, P.x 0 ≤ P.x i := by
    intro i h
    induction i with
    | zero => exact le_rfl
    | succ j ih => exact (ih (by omega)).trans (P.step j h).le
  apply intervalIntegral.integral_mono_interval (P.inside 0 (Nat.zero_le _)).1.le
    (ht P.n le_rfl) (P.inside P.n le_rfl).2.le _ hi
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact density_nonneg hE hG hb hA (hw.range t (Ioc_subset_Icc_self ht))

theorem Grid.limit_le (P : Grid L S) (hL : 0 < L) (hE : 0 < E) (hG : 0 < G)
    (hA : 0 < A) {b α : ℕ → ℝ} (hb : ∀ n, 0 < b n) (hp : ∀ n, 0 < α n)
    (ha : Tendsto α atTop (𝓝 A)) {w : ℕ → Pair} {u : ℝ → ℝ} {r : ℝ}
    (hw : ∀ n, Admissible 0 L (w n).1 (w n).2)
    (hc : ∀ t ∈ S, Tendsto (fun n => (w n).1 t) atTop (𝓝 (u t)) ∧
      Tendsto (fun n => (w n).2 t) atTop (𝓝 1))
    (he : Tendsto (fun n => raw L E G (b n) (α n) (w n)) atTop (𝓝 r)) :
    P.bill E G A u ≤ r := by
  apply le_of_tendsto_of_tendsto' _ he (fun n => P.sum_le hL hE hG (hb n) (hp n) (hw n))
  apply tendsto_finsetSum
  intro i hi
  have h := Finset.mem_range.mp hi
  have hx := hc _ (P.good i h.le)
  have hy := hc _ (P.good (i+1) h)
  have k := (fee_limit (P.step i h) hE hG hA ha hx.1 hy.1).sub
    ((((hx.2.const_sub 2).sub hy.2)).const_mul (2*G/π))
  simpa only [show (2:ℝ)-1-1 = 0 by norm_num,mul_zero,sub_zero] using k

/-- Full lower inequality, for every converging L¹ × L¹ sequence. -/
theorem gamma_liminf (hL : 0 < L) (hE : 0 < E) (hG : 0 < G) (hA : 0 < A)
    {b α : ℕ → ℝ} (hb : ∀ n, 0 < b n) (hp : ∀ n, 0 < α n)
    (ht : Tendsto b atTop (𝓝 0)) (ha : Tendsto α atTop (𝓝 A))
    {p : State L} {P : ℕ → State L} (hc : Tendsto P atTop (𝓝 p)) :
    target E G A p ≤ liminf (fun n => phase E G (b n) (α n) (P n)) atTop := by
  by_cases hf : liminf (fun n => phase E G (b n) (α n) (P n)) atTop = ∞
  · rw [hf]; exact le_top
  obtain ⟨hv,ψ,w,hψ,hw,hlim,he⟩ := liminf_fields hL hE hG hb hp ht hc hf
  rw [target,ite_eq_left hv]
  let S := {t | Tendsto (fun n => (w n).1 t) atTop (𝓝 (p.1 t)) ∧
    Tendsto (fun n => (w n).2 t) atTop (𝓝 1)}
  refine iInf_le_of_le (⟨S,hlim⟩ : {s : Set ℝ // ∀ᵐ t ∂rod L, t ∈ s}) ?_
  apply iSup_le
  intro R
  have h := R.limit_le hL hE hG hA (fun n => hb (ψ n)) (fun n => hp (ψ n)) (ha.comp hψ)
    (fun n => (hw n).1) (fun _ ht => ht) he
  exact (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_toReal hf).le

end LeanPF.Gamma
