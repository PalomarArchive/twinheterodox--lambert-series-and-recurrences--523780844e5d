module
public import MersenneShifts.Basic

@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts

theorem small {n : ℕ} (hn : 4 ≤ n) : z n ≤ 1/16 := by
  have h := za hn
  norm_num [z] at h
  exact h

theorem pay {n : ℕ} {b : ℝ} (hn : 4 ≤ n) (lo : 1 ≤ b) (hi : b ≤ 4) :
    value (n+1) b = z n / (2 - b * z n) := by
  have hp := zp n
  have h : b * z n < 1 := by nlinarith [small hn]
  rw [value, ite_eq_right (by linarith : b ≠ 0),
    fraction (by rw [zs]; linarith : b * z (n+1) < 1), zs]
  have : 0 < 2 - b * z n := by linarith
  have : 0 < 1 - b * (z n / 2) := by linarith
  field_simp

theorem cost {n : ℕ} {b : ℝ} (hn : 4 ≤ n) (lo : 11/3 ≤ b) (hi : b ≤ 4) :
    ordinary n ≤ value (n+1) b + tail (n+1) ∧
    value (n+1) b < ordinary (n+1) + z n ^ 2 := by
  have hp := zp n
  have hs := small hn
  have h1 : 0 < 1 - z n := by linarith
  have h2 : 0 < 2 - z n := by linarith
  have h3 : 0 < 2 - 11/3 * z n := by linarith
  have h4 : 0 < 2 - 4 * z n := by linarith
  have hb : 0 < 2 - b * z n := by nlinarith
  rw [pay hn (by linarith) hi]
  constructor
  · have ht := (tail_bounds (n+1)).1
    rw [zs] at ht
    apply le_trans _ (add_le_add (show z n / (2 - 11/3*z n) ≤ z n / (2 - b*z n) from by
      gcongr) ht)
    rw [ord_eq (by omega)]
    have hp6 : 0 < 2 * 3 - z n * 11 := by linarith
    field_simp
    nlinarith [pow_pos hp 3, pow_pos hp 4]
  · have hw : ordinary (n+1) = z n / (2 - z n) := by
      simpa [value, ordinary] using (pay hn (b := 1) le_rfl (by norm_num))
    apply lt_of_le_of_lt (show z n / (2 - b*z n) ≤ z n / (2 - 4*z n) from by gcongr)
    rw [hw]
    have hp2 : 0 < 2 - z n * 4 := by linarith
    field_simp
    nlinarith [mul_pos hp (show 0 < 1 - 10 * z n + 4 * z n ^ 2 by nlinarith)]

/-- A remainder above the ordinary tail means that the previous gap was skipped. -/
def digit (b : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  if tail n < r then b else if ordinary (n+1) < r then 1 else 0

theorem changed {b r : ℝ} {n : ℕ} (lo : 1 < b) :
    1 < digit b n r ↔ tail n < r := by
  unfold digit
  split
  · constructor <;> intros <;> linarith
  · split <;> constructor <;> intro <;> linarith

def Fits (n : ℕ) (r : ℝ) := 0 < r ∧ (r ≤ tail n ∨ r ≤ ordinary n)

theorem fits_step {n : ℕ} {b r : ℝ} (hn : 3 ≤ n) (lo : 11/3 ≤ b) (hi : b ≤ 4)
    (h : Fits n r) (first : n = 3 → r ≤ tail n) :
    Fits (n+1) (r - value (n+1) (digit b n r)) := by
  obtain ⟨hr, he⟩ := h
  unfold digit
  split
  · rename_i hg
    have h4 : 4 ≤ n := by
      by_contra! hlt
      exact (not_lt_of_ge (first (by omega))) hg
    obtain ⟨hc, hl⟩ := cost h4 lo hi
    have hz : z n ^ 2 < tail (n+1) := by
      have ht := (tail_bounds (n+1)).1
      rw [zs] at ht
      nlinarith [small h4, zp n]
    rw [tailStep] at hg
    have hm := he.resolve_left (not_le.mpr (by rw [tailStep]; exact hg))
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · rename_i hg
    split
    · rename_i ha
      have hw : value (n+1) 1 = ordinary (n+1) := by simp [value, ordinary]
      rw [hw]
      rw [tailStep] at hg
      exact ⟨by linarith, Or.inl (by linarith)⟩
    · rename_i hs
      simp only [value, ite_true, sub_zero]
      exact ⟨hr, Or.inr (le_of_not_gt hs)⟩

end MersenneShifts
