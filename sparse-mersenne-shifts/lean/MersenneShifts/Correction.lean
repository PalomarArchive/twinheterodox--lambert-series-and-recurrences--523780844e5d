module
public import MersenneShifts.Basic
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic

@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts

/-- Amount lost by changing the shift back from four to one. -/
def correction (s : ℕ) : ℝ := value s ((4 : ℕ) : ℝ) - ordinary s

namespace Restoration

def A (s : ℕ) := (2^(s-2)-1) * (2^s-1)

def common (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => Nat.lcm (common a i) (A (a i))

theorem apos {s : ℕ} (h : 3 ≤ s) : 0 < A s := by
  have h1 : 1 < 2^(s-2) := Nat.one_lt_pow (by omega) (by decide)
  have h2 : 1 < 2^s := Nat.one_lt_pow (by omega) (by decide)
  exact Nat.mul_pos (by omega) (by omega)

theorem abnd {s : ℕ} (h : 3 ≤ s) : A s ≤ 4^(s-1) := by
  calc A s
    _ ≤ 2^(s-2) * 2^s := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    _ = 4^(s-1) := by rw [← pow_add, show s - 2 + s = 2 * (s-1) by omega, pow_mul]; rfl

variable {a : ℕ → ℕ}

theorem cpos (h : ∀ i, 3 ≤ a i) (k : ℕ) : 0 < common a k := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih => exact Nat.lcm_pos ih (apos (h k))

theorem cdvd {i k : ℕ} (h : i < k) : A (a i) ∣ common a k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [common]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|hl
    · exact Nat.dvd_lcm_right _ _
    · exact (ih hl).trans (Nat.dvd_lcm_left _ _)

theorem cbnd (h : ∀ i, 3 ≤ a i) (k : ℕ) :
    common a k ≤ 4^(∑ i ∈ Finset.range k, a i) := by
  induction k with
  | zero => simp [common]
  | succ k ih =>
    rw [common, Finset.sum_range_succ, pow_add]
    exact (Nat.le_of_dvd (Nat.mul_pos (cpos h k) (apos (h k)))
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))).trans
        (Nat.mul_le_mul ih ((abnd (h k)).trans (Nat.pow_le_pow_right (by decide) (by omega))))

theorem corr_eq {s : ℕ} (hs : 3 ≤ s) : correction s = 3 / (4 * (A s : ℝ)) := by
  have hl : (4:ℝ) < 2^s := by
    exact lt_of_lt_of_le (by norm_num : (4:ℝ) < 2^3) (pow_le_pow_right₀ (by norm_num) hs)
  have h : (2:ℝ)^s = 2^(s-2) * 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega)]
  have h1 : 1 ≤ 2^(s-2) := Nat.one_le_pow _ _ (by decide)
  have h2 : 1 ≤ 2^s := Nat.one_le_pow _ _ (by decide)
  unfold correction
  push_cast
  unfold A value ordinary
  rw [ite_eq_right (by norm_num), Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2]
  push_cast
  rw [show 4 * ((2 ^ (s-2) - 1) * (2 ^ s - 1)) = ((2:ℝ)^s - 4) * (2^s-1) by
    rw [h]; ring]
  have h3 : (2:ℝ)^s - 1 ≠ 0 := by linarith
  have h4 : (2:ℝ)^s - 4 ≠ 0 := by linarith
  field_simp
  ring

theorem corr_bounds {s : ℕ} (hs : 3 ≤ s) :
    0 < correction s ∧ correction s ≤ 12 / 4^s := by
  have hl : (8:ℝ) ≤ 2^s := by
    exact le_trans (by norm_num : (8:ℝ) ≤ 2^3) (pow_le_pow_right₀ (by norm_num) hs)
  unfold correction
  push_cast
  rw [value, ite_eq_right (by norm_num), ordinary]
  have h1 : 0 < (2:ℝ)^s - 1 := by linarith
  have h4 : 0 < (2:ℝ)^s - 4 := by linarith
  rw [show (1:ℝ) / (2^s-4) - 1 / (2^s-1) = 3 / ((2^s-4)*(2^s-1)) by field_simp; ring, show (4:ℝ)^s = (2^s)^2 by rw [← pow_mul, mul_comm s, pow_mul]; norm_num]
  constructor
  · exact div_pos (by norm_num) (mul_pos h4 h1)
  · rw [div_le_div_iff₀ (mul_pos h4 h1) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ (2:ℝ)^s by positivity)]

end Restoration
end MersenneShifts
