module
public import MersenneShifts.Basic

@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts

theorem gap_bounds {n : ℕ} (hn : 1 ≤ n) :
    z n + z n ^ 2 ≤ gap n ∧ gap n < ordinary n := by
  have h := zhalf hn
  have hc : 1 / (8:ℝ)^n = z n ^ 3 := by
    rw [z, ← pow_mul, Nat.mul_comm, pow_mul, div_pow]
    norm_num [one_div]
    rw [one_div, inv_pow]
  unfold gap
  rw [hc, ord_eq hn]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (by linarith : 0 < 1 - z n)]
    nlinarith [pow_pos (zp n) 4]
  · exact sub_lt_self _ (pow_pos (zp n) 3)

theorem nonneg {x : ℝ} {u : ℕ → ℝ} (h : Expansion x u) (i : ℕ) :
    0 ≤ value i (u i) := by
  rcases h.1 i with he | ⟨hl,hr⟩
  · simp [he, value]
  · unfold value
    split
    · exact le_rfl
    · exact (one_div_pos.mpr (sub_pos.mpr hr)).le

theorem gap_tail {n : ℕ} {u : ℕ → ℝ} (hn : 1 ≤ n) (h : Expansion (gap n) u) :
    HasSum (fun i => value (i+(n+1)) (u (i+(n+1)))) (gap n) := by
  have hz : ∑ i ∈ Finset.range (n+1), value i (u i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hu : u i = 0
    · simp [hu,value]
    obtain ⟨hl,hr⟩ := (h.1 i).resolve_left hu
    have hle := h.2.2.summable.le_tsum i (fun j _ => nonneg h j)
    rw [h.2.2.tsum_eq, value, ite_eq_right hu] at hle
    have hpow : (2:ℝ)^i ≤ 2^n :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have hf : ordinary n ≤ 1 / (2^i - u i) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    exact ((gap_bounds hn).2.not_ge (hf.trans hle)).elim
  simpa only [hz, sub_zero] using (hasSum_nat_add_iff' (n+1)).mpr h.2.2

/-- A uniform cubic error, charged to the dyadic mass of the tail. -/
theorem majorant {n j : ℕ} (hn : 4 ≤ n) (hj : n < j) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 4) :
    value j b ≤ z j + b * z j ^ 2 + 32 * z n ^ 2 * z j := by
  have h := za (Nat.le_of_lt hj)
  have hs : z j ≤ 1/16 := by
    apply le_trans h
    have ht := za hn
    norm_num [z] at ht
    exact ht
  have hp := zp j
  have hq := zp n
  unfold value
  split
  · positivity
  · have he : b * z j ≤ 1/4 := by nlinarith
    rw [fraction (by linarith : b * z j < 1), div_le_iff₀ (by linarith : 0 < 1 - b * z j)]
    have hsq : b^2 * z j ^ 2 ≤ 16 * z n ^ 2 := by
      gcongr
      nlinarith
    have h₁ := mul_le_mul_of_nonneg_right hsq hp.le
    have h₂ := mul_le_mul_of_nonneg_right he (show 0 ≤ z n ^ 2 * z j by positivity)
    linarith [show 0 < z n ^ 2 * z j by positivity]

/-- Inside the first block of exponents, at most one shift can exceed one. -/
theorem block {u : ℕ → ℝ} (hd : Doubles u) (n : ℕ) :
    ∃ k : ℕ, ∀ i : ℕ, 1 < u (i+(n+1)) → i+(n+1) < 2*(n+1) → i = k := by
  by_cases h : ∃ i : ℕ, 1 < u (i+(n+1)) ∧ i+(n+1) < 2*(n+1)
  · obtain ⟨k,hk,hk'⟩ := h
    refine ⟨k, fun i hi hi' => ?_⟩
    rcases lt_trichotomy i k with lt | eq | gt
    · have := hd _ _ (by omega : i+(n+1) < k+(n+1)) hi hk
      omega
    · exact eq
    · have := hd _ _ (by omega : k+(n+1) < i+(n+1)) hk hi
      omega
  · exact ⟨0, fun i hi hi' => (h ⟨i,hi,hi'⟩).elim⟩

theorem gap_ceiling {B : ℝ} (hb : 1 ≤ B) (hb' : B ≤ 4) {n : ℕ} (hn : 4 ≤ n)
    {u : ℕ → ℝ} (h : Expansion (gap n) u) (cap : ∀ j, u j ≤ B) (hd : Doubles u) :
    gap n ≤ z n + z n ^ 2 / 3 + 33 * z n ^ 2 * z n + (B-1) * z n ^ 2 / 4 := by
  obtain ⟨k,hk⟩ := block hd n
  apply hasSum_le _ (gap_tail (by omega) h)
    ((((geo n).add (squares n)).add ((geo n).mul_left (33 * z n^2))).add
      (hasSum_ite_eq k ((B-1)*z n^2/4)))
  intro i
  let j := i+(n+1)
  have hj : n < j := by unfold j; omega
  have h0 : 0 ≤ u j := by rcases h.1 j with e|e <;> linarith
  have hp := zp n
  have hq := zp j
  have hmax := cap j
  have he := majorant hn hj h0 (hmax.trans hb')
  have ho : 0 ≤ z n ^ 2 * z j := by positivity
  change value j (u j) ≤ z j + z j^2 + 33*z n^2*z j + if i = k then (B-1)*z n^2/4 else 0
  by_cases hij : i = k
  · rw [ite_eq_left hij]
    have hj' : z j ≤ z n / 2 := by rw [← zs]; exact za hj
    have hcost : (u j - 1)*z j^2 ≤ (B-1)*(z n/2)^2 := by
      apply le_trans (mul_le_mul_of_nonneg_right (by linarith : u j-1 ≤ B-1) (sq_nonneg _))
      have : 0 ≤ B-1 := by linarith
      gcongr
    linarith
  rw [ite_eq_right hij]
  by_cases hu : 1 < u j
  · have hlate : 2*(n+1) ≤ j := le_of_not_gt (fun hearly => hij (hk i hu hearly))
    have hj' : z j ≤ z n^2 / 4 := by
      apply le_trans (za hlate)
      rw [two_mul, z, pow_add]
      change z (n+1) * z (n+1) ≤ z n ^ 2 / 4
      rw [zs]
      exact le_of_eq (by ring)
    have hcost := mul_le_mul_of_nonneg_right (hmax.trans hb') (sq_nonneg (z j))
    linarith [mul_le_mul_of_nonneg_right hj' hq.le, sq_nonneg (z j)]
  · linarith [mul_le_mul_of_nonneg_right (le_of_not_gt hu) (sq_nonneg (z j))]

/-- Proposition 3. The obstruction applies to all real shifts in the interval. -/
theorem forbidden {B : ℝ} (hb : 1 ≤ B) (hl : B < 11/3) :
    ∀ᶠ n in atTop, ¬ ∃ u : ℕ → ℝ, Expansion (gap n) u ∧ (∀ j, u j ≤ B) ∧ Doubles u := by
  filter_upwards [eventually_ge_atTop 4,
    zlim.eventually (gt_mem_nhds (show (0:ℝ) < (11/3-B)/132 by linarith))] with n hn he
  rintro ⟨u,h,cap,hd⟩
  have hm := gap_ceiling hb (by linarith) hn h cap hd
  change z n < _ at he
  linarith [(gap_bounds (n := n) (by omega)).1, mul_lt_mul_of_pos_right he (sq_pos_of_pos (zp n))]

/-- Count changed positions in [0,X]. Index zero is always omitted. -/
def count (u : ℕ → ℝ) (X : ℕ) : ℕ :=
  ((Finset.range (X+1)).filter (fun i => 1 < u i)).card

/-- When B ≤ 3, every position in (3k,4k] is forced for the target at n = 3k. -/
theorem force_block {k : ℕ} (hk : 5 ≤ k) {u : ℕ → ℝ}
    (h : Expansion (gap (3*k)) u) (cap : ∀ i, u i ≤ 3) :
    k ≤ count u (4*k) := by
  have hforce : ∀ j, 3*k < j → j ≤ 4*k → 1 < u j := by
    intro j hlo hhi
    by_contra! he
    let n := 3*k
    have hn : 4 ≤ n := by unfold n; omega
    let t := j - (n+1)
    have hj : t + (n+1) = j := by unfold t n; omega
    have hsum : gap n + 2 * z j^2 ≤ z n + 3 * (z n ^ 2 / 3) + 32 * z n ^ 2 * z n := by
      apply hasSum_le _ ((gap_tail (n := n) (by omega) h).add (hasSum_ite_eq t (2 * z j^2)))
        (((geo n).add ((squares n).mul_left 3)).add ((geo n).mul_left (32 * z n^2)))
      intro i
      let m := i+(n+1)
      have h0 : 0 ≤ u m := by rcases h.1 m with e|e <;> linarith
      have hm := majorant hn (by unfold m; omega : n < m) h0 (by linarith [cap m])
      change value m (u m) + (if i = t then 2 * z j^2 else 0) ≤
        z m + 3 * z m^2 + 32 * z n ^ 2 * z m
      split
      · rename_i hit
        have hjm : j = m := by rw [← hj]; unfold m; rw [hit]
        rw [hjm] at he ⊢
        linarith [mul_le_mul_of_nonneg_right he (sq_nonneg (z m))]
      · linarith [mul_le_mul_of_nonneg_right (cap m) (sq_nonneg (z m))]
    have hpow : z n ^ 3 ≤ z j ^ 2 / 32 := by
      have := za (show j*2+5 ≤ n*3 by unfold n; omega)
      unfold z at this ⊢
      rw [pow_add, pow_mul _ n 3, pow_mul _ j 2] at this
      linarith
    linarith [(gap_bounds (n := n) (by omega)).1, sq_pos_of_pos (zp j)]
  have hsub : Finset.Ioc (3*k) (4*k) ⊆
      (Finset.range (4*k+1)).filter (fun i => 1 < u i) := by
    intro j hj
    obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hforce j ha hb⟩
  unfold count
  have hh := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at hh
  omega

end MersenneShifts
