module
public import MersenneShifts.Reduction

@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

def unitDigit (d : ℝ) (q : ℕ) : ℤ :=
  if d = 0 then 0 else if d = 1 then 1 else 4^q

def bits (d : ℝ) (i m : ℕ) : ℤ :=
  if i ∣ m then unitDigit d (m/i-1) else 0

def remainder (d : ℝ) (i y : ℕ) : ℝ :=
  unitDigit d (y/i) * 2^(y%i) * value i d

def valid (d : ℝ) := d = 0 ∨ d = 1 ∨ d = 4

theorem initial {i : ℕ} (d : ℝ) : remainder d i 0 = value i d := by
  by_cases h : d = 0
  · simp [h,remainder,value]
  · simp [remainder,unitDigit,h]

theorem step {i y : ℕ} (hi : 3 ≤ i) {d : ℝ} (hd : valid d) :
    2*remainder d i y = (bits d i (y+1):ℝ) + remainder d i (y+1) := by
  have hip : 0 < i := by omega
  have hl : (4:ℝ) < 2^i :=
    lt_of_lt_of_le (by norm_num : (4:ℝ)<2^3) (pow_le_pow_right₀ (by norm_num) hi)
  have hmod := Nat.div_add_mod y i
  have hn := Nat.div_add_mod (y+1) i
  rw [Nat.succ_div] at hn
  unfold remainder bits
  rw [Nat.succ_div]
  split_ifs with h
  · rw [ite_eq_left h,mul_add,mul_one,Nat.mod_eq_zero_of_dvd h] at hn
    have he : y%i + 1 = i := by omega
    simp only [Nat.add_sub_cancel,Nat.mod_eq_zero_of_dvd h,pow_zero,mul_one,
      show 2 * (↑(unitDigit d (y/i)) * (2:ℝ)^(y%i) * value i d) =
        ↑(unitDigit d (y/i)) * 2^i * value i d by
          have e : (2:ℝ)^i = 2^(y%i)*2 := by rw [← pow_succ, he]
          rw [e];ring]
    have h1 : 0 < (2:ℝ)^i-1 := by linarith
    have h4 : 0 < (2:ℝ)^i-4 := by linarith
    rcases hd with rfl|rfl|rfl
    · simp [unitDigit,value]
    · norm_num [unitDigit,value]
      field_simp
      ring
    · norm_num [unitDigit,value,pow_succ]
      field_simp
      ring
  · simp only [ite_eq_right h,add_zero] at hn ⊢
    rw [show (y+1)%i = y%i+1 by omega,pow_succ]
    push_cast
    ring

theorem small {i y P : ℕ} (hi : 3 ≤ i) {d : ℝ} (hd : valid d)
    (hp : y/i ≤ P) : |remainder d i y| ≤ (4:ℝ)^P := by
  have hpos := Nat.mod_lt y (by omega : 0 < i)
  have hb : (2:ℝ)^(y%i)*2 ≤ 2^i := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hpos
  have hl : (8:ℝ) ≤ 2^i :=
    le_trans (by norm_num : (8:ℝ) ≤ 2^3) (pow_le_pow_right₀ (by norm_num) hi)
  have hu : |(unitDigit d (y/i):ℝ)| ≤ 4^P := by
    unfold unitDigit
    split_ifs <;> norm_num
    · exact one_le_pow₀ (by norm_num)
    · exact pow_le_pow_right₀ (by norm_num) hp
  have hd' : |(2:ℝ)^(y%i) * value i d| ≤ 1 := by
    rcases hd with rfl|rfl|rfl
    · simp [value]
    · have h : 0 < (2:ℝ)^i - 1 := by linarith
      rw [value,ite_eq_right (by norm_num),abs_of_pos (by positivity),← mul_div_assoc,
        div_le_iff₀ h]
      linarith
    · have h : 0 < (2:ℝ)^i - 4 := by linarith
      rw [value,ite_eq_right (by norm_num),abs_of_pos (by positivity),← mul_div_assoc,
        div_le_iff₀ h]
      linarith
  rw [remainder,mul_assoc,abs_mul]
  exact (mul_le_mul hu hd' (abs_nonneg _) (by positivity)).trans (by simp)

end MersenneShifts.Stages.Binary
