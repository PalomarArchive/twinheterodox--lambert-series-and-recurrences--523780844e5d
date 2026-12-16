module

public import HigherLucas.Values
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace HigherLucas
open Real


lemma term_bound (b : ℝ) (hb : 0 < b) (k i : ℕ) :
    ‖((i : ℝ) + 1)^k / (b^(i+1) + (b^(i+1))⁻¹)‖ ≤
      (((i + 1 : ℕ) : ℝ)^k * b⁻¹^(i+1)) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Nat.cast_add, Nat.cast_one,
    inv_pow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (le_add_of_nonneg_right (by positivity))

/-- Absolute convergence for every numerator power at a positive reciprocal base. -/
theorem converges (b : ℝ) (hb : 1 < b) (k : ℕ) :
    Summable fun i : ℕ ↦ ‖((i : ℝ) + 1)^k / (b^(i+1) + (b^(i+1))⁻¹)‖ := by
  have hp : 0 < b := zero_lt_one.trans hb
  have hi : ‖b⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_lt_one_of_one_lt₀ hb
  have hs : Summable (fun n : ℕ ↦ (n : ℝ)^k * (b⁻¹)^n) :=
    summable_pow_mul_geometric_of_norm_lt_one k hi
  have ht : Summable (fun n : ℕ ↦ ((↑(n+1) : ℝ)^k * b⁻¹^(n+1))) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)^k * (b⁻¹)^n) 1).mpr hs
  apply Summable.of_nonneg_of_le _ _ ht
  · exact fun _ ↦ norm_nonneg _
  · exact term_bound b hp k

theorem as_q_beta (q : ℝ) (hq : 0 < q) (j : ℕ) (hj : 1 ≤ j) :
    value q⁻¹ j = ∑' i : ℕ, ((i : ℝ) + 1)^(2*j-1) * q^(i+1) / (1 + q^(2*(i+1))) := by
  rw [value, ite_eq_right (by omega)]
  refine tsum_congr fun i ↦ ?_
  rw [inv_pow, inv_inv, pow_mul' q 2]
  field_simp

end HigherLucas
