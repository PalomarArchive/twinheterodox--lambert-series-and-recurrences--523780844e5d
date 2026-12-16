module

public import HigherLucas.Rising
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset


/-- Order s+1 at a pole. -/
def kernel (s : ℕ) (z : ℝ) := 1 / (1-z)^(s+1)

variable {z : ℝ}

lemma positive_series (s : ℕ) (h : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ evaluate s ((n:ℝ)+1) * z^(n+1))
      ((s.factorial:ℝ) * (kernel s z - 1)) := by
  have hh := (hasSum_choose_mul_geometric_of_norm_lt_one s h).mul_left (s.factorial:ℝ)
  have H : HasSum (fun n : ℕ ↦ evaluate s n * z^n) (s.factorial * kernel s z) := by
    simpa only [evaluate_pos, mul_assoc, kernel] using hh
  have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ evaluate s n * z^n) 1).mpr H
  simpa [evaluate_pos, mul_sub] using h1

lemma negative_series (s : ℕ) (h : ‖z‖ < 1) (hz : 0 < z) :
    HasSum (fun n : ℕ ↦ evaluate s (-((n:ℝ)+1)) * z^(n+1))
      (-((s.factorial:ℝ) * kernel s z⁻¹)) := by
  have h1 := (hasSum_descFactorial_mul_geometric_of_norm_lt_one s h).mul_left
    ((-1:ℝ)^s * z)
  convert h1 using 1
  · funext n
    rw [evaluate_neg,pow_succ]
    ring
  · rw [kernel, show 1-z⁻¹ = -(1-z) / z by field_simp; ring, div_pow, ← neg_one_mul (1-z),
      mul_pow, pow_succ (-1:ℝ),pow_succ z]
    have hs : (-1:ℝ)^s * (-1)^s = 1 := by rw [←mul_pow]; simp
    have hz1 : 0 < 1-z := sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) h)
    field_simp
    linear_combination -hs

lemma kernel_expansion (m s : ℕ) (hs : s ≤ 2*m) (h : ‖z‖ < 1) (hz : 0 < z) :
    HasSum (fun n : ℕ ↦ (∑ i ∈ range m, (numerator s i : ℝ)*((n:ℝ)+1)^(2*i+1)) * z^(n+1))
      ((s.factorial:ℝ) * (kernel s z - 1 + kernel s z⁻¹)) := by
  simp_rw [← evaluate_diff m s hs, sub_mul]
  simpa only [sub_neg_eq_add,mul_add] using (positive_series s h).sub (negative_series s h hz)

end HigherLucas
