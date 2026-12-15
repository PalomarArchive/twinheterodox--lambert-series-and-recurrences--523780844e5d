module
public import MersenneShifts.Obstruction
@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts

theorem cubes (n : ℕ) : HasSum (fun i => z (i + (n+1)) ^ 3) (z n ^ 3 / 7) := by
  have h := (hasSum_geometric_of_lt_one (r := ((1:ℝ)/2)^3) (by norm_num) (by norm_num)).mul_right (z (n+1)^3)
  simp only [z, pow_add, mul_pow, ← pow_mul] at h ⊢
  convert h using 1
  · ext i; rw [Nat.mul_comm 3 i]
  · ring

theorem cubic_majorant {j : ℕ} (hj : 5 ≤ j) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 3) :
    value j b ≤ z j + b * z j ^ 2 + 10 * z j ^ 3 := by
  have hs : z j ≤ 1/32 := by have := za hj; norm_num [z] at this; exact this
  have hp := zp j
  have he : b * z j ≤ 3/32 := by nlinarith
  unfold value
  split
  · positivity
  rw [fraction (by linarith : b * z j < 1), div_le_iff₀ (by linarith : 0 < 1 - b * z j)]
  have h2 : b^2 ≤ 9 := by nlinarith
  have := mul_le_mul_of_nonneg_right h2 (pow_pos hp 3).le
  linarith [mul_le_mul_of_nonneg_right he (pow_pos hp 3).le,pow_pos hp 3]

/-- Every shift in the full forced interval exceeds two, even for real shifts. -/
theorem forced_interval {n : ℕ} (hn : 4 ≤ n) {u : ℕ → ℝ}
    (h : Expansion (gap n) u) (cap : ∀ i, u i ≤ 3) :
    (∀ j, n < j → j ≤ 3*n/2-1 → 2 < u j) ∧
    3*n/2-1-n ≤ count u (3*n/2-1) := by
  have hf : ∀ j, n < j → j ≤ 3*n/2-1 → 2 < u j := by
    intro j hlo hhi
    by_contra! he
    let t := j - (n+1)
    have hj : t + (n+1) = j := by unfold t; omega
    have hsum : gap n + z j^2 ≤ z n + 3 * (z n ^ 2 / 3) + 10 * (z n ^ 3 / 7) := by
      apply hasSum_le _ ((gap_tail (n := n) (by omega) h).add (hasSum_ite_eq t (z j^2)))
        (((geo n).add ((squares n).mul_left 3)).add ((cubes n).mul_left 10))
      intro i
      let m := i+(n+1)
      have h0 : 0 ≤ u m := by rcases h.1 m with e|e <;> linarith
      have hm := cubic_majorant (by unfold m; omega : 5 ≤ m) h0 (cap m)
      change value m (u m) + (if i = t then z j^2 else 0) ≤ z m + 3 * z m^2 + 10 * z m ^ 3
      split
      · rename_i hit
        have hjm : j = m := by rw [← hj]; unfold m; rw [hit]
        rw [hjm] at he ⊢
        linarith [mul_le_mul_of_nonneg_right he (sq_nonneg (z m))]
      · linarith [mul_le_mul_of_nonneg_right (cap m) (sq_nonneg (z m))]
    have hpow : z n ^ 3 ≤ z j ^ 2 / 4 := by
      have := za (show j*2+2 ≤ n*3 by omega)
      unfold z at this ⊢
      rw [pow_add, pow_mul _ n 3, pow_mul _ j 2] at this
      linarith
    linarith [(gap_bounds (n := n) (by omega)).1, sq_pos_of_pos (zp j)]
  refine ⟨hf,?_⟩
  rw [← Nat.card_Ioc]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by linarith [hf j ha hb]⟩

end MersenneShifts
