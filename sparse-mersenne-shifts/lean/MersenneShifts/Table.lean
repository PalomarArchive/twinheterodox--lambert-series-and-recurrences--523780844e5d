module
public import MersenneShifts.Blocks

@[expose] public section
noncomputable section
namespace MersenneShifts

/-- The rational lower bound for the ordinary tail. -/
def lowerTail (n : ℕ) := z n + z n ^ 2 / 3

theorem lower_cost {n : ℕ} {b : ℝ} (hn : 4 ≤ n) (lo : 11/3 ≤ b) (hi : b ≤ 4) :
    ordinary n ≤ value (n+1) b + lowerTail (n+1) ∧
    value (n+1) b ≤ z n / 2 + 8/7 * z n ^ 2 := by
  have hp := zp n
  have hs := small hn
  have h1 : 0 < 1 - z n := by linarith
  have h3 : 0 < 2 - 11/3 * z n := by linarith
  have h4 : 0 < 2 - 4 * z n := by linarith
  have hb : 0 < 2 - b * z n := by nlinarith
  rw [pay hn (by linarith) hi]
  constructor
  · apply le_trans _ (add_le_add_left (show z n / (2 - 11/3*z n) ≤ z n / (2 - b*z n) from by
      gcongr) _)
    rw [ord_eq (by omega), lowerTail, zs]
    have hp6 : 0 < 2 * 3 - z n * 11 := by linarith
    field_simp
    nlinarith [pow_pos hp 3, pow_pos hp 4]
  · apply le_trans (show z n / (2 - b*z n) ≤ z n / (2 - 4*z n) from by gcongr)
    rw [div_le_iff₀ h4]
    linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (z n))]

/-- Lemmas 4 and 5. Both comparison tables preserve the residual bounds.
After the last row the residual before each position through 2n exceeds the ordinary term. -/
theorem comparison_table {n : ℕ} {b r : ℝ} (hn : 4 ≤ n) (lo : 11/3 ≤ b) (hi : b ≤ 4)
    (U : ℕ → ℝ) (hU : U = tail ∨ U = lowerTail) (hr : 0 < r) (hr' : r ≤ U (n-1)) :
    (r ≤ U n → 0 < r ∧ r ≤ U n) ∧
    (ordinary n < r → 0 < r - ordinary n ∧ r - ordinary n ≤ U n) ∧
    (U n < r → r ≤ ordinary n →
      0 < r - value (n+1) b ∧ r - value (n+1) b ≤ U (n+1) ∧
      ∀ j : ℕ, n+1 < j → j ≤ 2*n →
        ordinary j < r - value (n+1) b - (tail (n+1) - tail (j-1))) := by
  have low (i : ℕ) : lowerTail i ≤ U i := by
    rcases hU with rfl | rfl
    · exact (tail_bounds i).1
    · exact le_rfl
  refine ⟨fun h => ⟨hr,h⟩, fun h => ⟨sub_pos.mpr h, ?_⟩, ?_⟩
  · rcases hU with rfl | rfl
    · have hstep := tailStep (n-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hstep
      linarith
    · unfold lowerTail at *
      rw [prev_z (by omega)] at hr'
      linarith [(ord_bounds (n := n) (by omega)).1]
  intro hgap hmax
  obtain ⟨hc,hv⟩ := lower_cost hn lo hi
  have hs := small hn
  have hp := zp n
  have hl := (low n).trans_lt hgap
  unfold lowerTail at hl
  refine ⟨by linarith [mul_le_mul_of_nonneg_right hs hp.le], by linarith [low (n+1)], ?_⟩
  intro j hj hj'
  have hstep := tailStep (j-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hstep
  have hz := za hj'
  rw [double_z] at hz
  have ht := finer (n+1)
  rw [zs] at ht
  linarith [(tail_bounds j).1, sq_nonneg (z j), sq_nonneg (z n)]

end MersenneShifts
