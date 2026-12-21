module

public import RareRepeats.Failure

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial

def unit (d : ℕ) : ℕ → ℤ
  | 0 => 0
  | y+1 => 2*unit d y + if d ∣ y+1 then 1 else 0

def rest (d y : ℕ) : ℝ := 2^(y%d) * w d

theorem unit_split {d : ℕ} (h : 0 < d) (y : ℕ) :
    (2:ℝ)^y * w d = unit d y + rest d y := by
  induction y with
  | zero => simp [unit,rest]
  | succ y ih =>
    rw [pow_succ, mul_right_comm, ih,unit]
    have r : y % d < d := Nat.mod_lt _ h
    have z : (y+1)%d = (y%d+1)%d := (Nat.mod_add_mod _ _ _).symm
    by_cases he : y%d+1 = d
    · rw [he, Nat.mod_self] at z
      have hd := Nat.dvd_of_mod_eq_zero z
      rw [ite_eq_left hd]
      push_cast
      unfold rest
      rw [z]
      have heq : (2:ℝ)^d * w d = 1 + w d := by
        have p : (0:ℝ) < 2^d - 1 := by linarith [two h]
        unfold w
        field_simp
        ring
      rw [show (2:ℝ)^d = 2^(y%d)*2 by rw [←pow_succ,he]] at heq
      linarith
    · rw [Nat.mod_eq_of_lt (by omega : y%d+1 < d)] at z
      have hd : ¬ d ∣ y+1 := by intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
      rw [ite_eq_right hd]
      unfold rest
      rw [z,pow_succ]
      push_cast
      ring

theorem rest_small {d : ℕ} (h : 0 < d) (y : ℕ) : rest d y ≤ 1 := by
  have ht : (2:ℝ)^(y%d+1) ≤ 2^d :=
    pow_le_pow_right₀ (by norm_num) (Nat.mod_lt _ h)
  have ha : (1:ℝ) ≤ 2^(y%d) := one_le_pow₀ (by norm_num)
  rw [pow_succ] at ht
  unfold rest w
  rw [←mul_div_assoc, div_le_iff₀ (by linarith [two h])]
  linarith

def load (f : ℕ → ℕ) (J L y : ℕ) : ℤ :=
  ∑ i ∈ Icc J L, (f i : ℤ) * unit i y

def resid (f : ℕ → ℕ) (J L y : ℕ) : ℝ :=
  ∑ i ∈ Icc J L, (f i : ℝ) * rest i y

def column (f : ℕ → ℕ) (J L y : ℕ) : ℤ :=
  ∑ i ∈ Icc J L, if i ∣ y then (f i : ℤ) else 0

theorem step_load (f : ℕ → ℕ) (J L y : ℕ) :
    load f J L (y+1) = 2*load f J L y + column f J L (y+1) := by
  unfold load column
  rw [mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [unit]
  split <;> ring

theorem decomp (f : ℕ → ℕ) (J L y : ℕ) (hj : 0 < J) :
    2^y * (∑ i ∈ Icc J L, (f i : ℝ) * w i) = load f J L y + resid f J L y := by
  unfold load resid
  push_cast
  rw [mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_left_comm,unit_split (hj.trans_le (mem_Icc.mp hi).1),mul_add]

theorem range_resid {f : ℕ → ℕ} {J : ℕ} (L y : ℕ) (hj : 0 < J) (hf : ∀ i, f i ≤ 2) :
    0 ≤ resid f J L y ∧ resid f J L y ≤ 2*L := by
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (wn i))
  calc
    _ ≤ ∑ _i ∈ Icc J L, (2:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have h := mul_le_mul_of_nonneg_left (rest_small (hj.trans_le (mem_Icc.mp hi).1) y)
        (Nat.cast_nonneg (α := ℝ) (f i))
      exact h.trans (by rw [mul_one]; exact_mod_cast hf i)
    _ ≤ 2*L := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      gcongr
      rw [Nat.card_Icc]
      omega

end Trial
end RareRepeats
