module
public import FixedShifts.Exclude
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open PrimeWords.Screen Filter

def radius (k i : ℕ) := 2^(i+k)
def limit (k i : ℕ) := (2*radius k i)^4
def denom (s : ℕ) := 16000*s
def height (k i : ℕ) := Nat.log 4 ((i+k)/denom (size k))
def cut (k i : ℕ) := Z (height k i)
def scale (k : ℕ) := 4*denom (size k)

variable {k i a s : ℕ}

theorem limit_eq (k i : ℕ) : limit k i = 2^((i+k+1)*4) := by
  unfold limit radius
  rw [pow_mul,pow_succ 2 (i+k),mul_comm 2]

theorem size_pos (k : ℕ) : 0 < size k := by unfold size; positivity
theorem denom_pos (k : ℕ) : 0 < denom (size k) := Nat.mul_pos (by decide) (size_pos _)
theorem scale_pos (k : ℕ) : 0 < scale k := Nat.mul_pos (by decide) (denom_pos _)
theorem cut_two (k i : ℕ) : 2 ≤ cut k i := Z_two _

theorem height_large (hk : 4^a * denom (size k) ≤ i) : a ≤ height k i := by
  refine Nat.le_log_of_pow_le (by decide) ?_
  exact (Nat.le_div_iff_mul_le (denom_pos k)).mpr (by omega)

theorem level_upper (k i : ℕ) : i+k+1 ≤ 4^(height k i)*scale k := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 4) ((i+k)/denom (size k))
  rw [Nat.div_lt_iff_lt_mul (denom_pos k),pow_succ,mul_assoc] at h
  exact h

theorem radius_lo (hi : denom (size k) ≤ i) :
    span (size k) (height k i+1) ≤ radius k i := by
  have pos : 0 < (i+k)/denom (size k) := Nat.div_pos (by omega) (denom_pos k)
  have h : 4^(height k i)*denom (size k) ≤ i+k :=
    (Nat.le_div_iff_mul_le (denom_pos k)).mp (Nat.pow_log_le_self _ pos.ne')
  unfold span Z radius
  rw [← pow_mul,pow_succ,mul_assoc]
  apply Nat.pow_le_pow_right (by decide)
  simpa [denom,← mul_assoc 4 4000] using h

theorem radius_hi (k i : ℕ) :
    2*radius k i ≤ (span (size k) (height k i+1))^8 := by
  have h := level_upper k i
  unfold span Z radius
  rw [mul_comm 2,← pow_succ,← pow_mul,← pow_mul,pow_succ 4]
  apply Nat.pow_le_pow_right (by decide)
  unfold scale denom at h
  linarith only [h]

theorem cut_le (hi : denom (size k) ≤ i) : cut k i ≤ radius k i :=
  (Zmono (Nat.le_succ _)).trans ((span_ge _ _ (size_pos _)).trans (radius_lo hi))

theorem radius_limit (k i : ℕ) : radius k i ≤ limit k i :=
  (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)).trans
    (Nat.le_self_pow (by decide : 4 ≠ 0) _)

theorem limit_cut (k i : ℕ) : limit k i ≤ (cut k i)^(scale k * 4) := by
  rw [limit_eq,cut,Z,← pow_mul,← mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (level_upper k i))

theorem cube (a : ℕ) (ha : 4 ≤ a) : a^3 ≤ 4^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ 4]
    have h : 4*(a+1) ≤ 5*a := by omega
    have he := Nat.pow_le_pow_left h 3
    linarith only [he,ih,Nat.zero_le (a^3)]

end FixedShifts.Screen
