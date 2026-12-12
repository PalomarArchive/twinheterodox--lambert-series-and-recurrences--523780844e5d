module

public import PrimeLambert.Definitions

@[expose] public section
noncomputable section
namespace PrimeLambert
open Real Finset Set


theorem deriv_abs (j : ℕ) (x : ℝ) : |iteratedDeriv j cos x| ≤ 1 := by
  obtain ⟨k,h⟩ : ∃ k, j = 2*k ∨ j = 2*k+1 := ⟨j/2, by omega⟩
  rcases h with rfl|rfl
  · simpa only [iteratedDeriv_even_cos, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using (abs_cos_le_one x)
  · simpa only [iteratedDeriv_odd_cos, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using (abs_sin_le_one x)

def approx (n : ℕ) (u x : ℝ) : ℝ :=
  ∑ k ∈ range (n+1), (iteratedDeriv k cos u / k.factorial) * x^k

theorem cosine_remainder (n : ℕ) (u x : ℝ) :
    |cos (u+x) - approx n u x| ≤ ((n+1).factorial : ℝ)⁻¹ * |x|^(n+1) := by
  by_cases hx : u = u+x
  · have h : x = 0 := by linarith
    subst x; rw [approx, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n))]
    · simp
    · intro k _ hk; rw [zero_pow hk, mul_zero]
  obtain ⟨y,_,hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hx
    contDiff_cos.contDiffOn
  have he : taylorWithinEval cos n (uIcc u (u+x)) u (u+x) = approx n u x := by
    rw [taylor_within_apply, approx]
    refine sum_congr rfl fun k _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx) contDiff_cos.contDiffAt
      left_mem_uIcc, add_sub_cancel_left, smul_eq_mul]
    ring
  rw [← he, hy, add_sub_cancel_left, abs_div, abs_mul, abs_pow, abs_of_nonneg (by positivity :
    (0:ℝ) ≤ (n+1).factorial), div_eq_inv_mul]
  gcongr
  simpa using mul_le_mul_of_nonneg_right (deriv_abs (n+1) y) (pow_nonneg (abs_nonneg x) (n+1))

end PrimeLambert
