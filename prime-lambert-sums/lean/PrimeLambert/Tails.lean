module

public import PrimeLambert.Bits

@[expose] public section
noncomputable section
namespace PrimeLambert
open Finset


theorem digit_sum (w : ℕ → ℤ) (J : ℝ) (hw : ∀ p, |(w p : ℝ)| ≤ J) :
    Summable (fun m => (digit w m : ℝ) * bin m) := by
  simpa only [Prod.swap_prod_mk, Function.uncurry_apply_pair, column] using
    (weighted_product w J hw).prod_symm.prod

theorem shift (w : ℕ → ℤ) (n k : ℕ) :
    (digit w (n + (k+1)) : ℝ) * bin (k+1) =
    2^n * ((digit w (k+(n+1)) : ℝ) * bin (k+(n+1))) := by
  rw [show k+(n+1) = n+(k+1) by omega, bin, bin, pow_add _ n, one_div_pow _ n]
  field_simp

theorem tails_sum (w : ℕ → ℤ) (J : ℝ) (hw : ∀ p, |(w p : ℝ)| ≤ J) (n : ℕ) :
    Summable (fun k => (digit w (n+(k+1)) : ℝ) * bin (k+1)) := by
  simp_rw [shift w n]
  exact ((summable_nat_add_iff (n+1)).mpr (digit_sum w J hw)).mul_left _

theorem tail_zero (w : ℕ → ℤ) (J : ℝ) (hw : ∀ p, |(w p : ℝ)| ≤ J) :
    tails w 0 = series (fun p => (w p : ℝ)) := by
  rw [expansion w J hw, (digit_sum w J hw).tsum_eq_zero_add]
  simp [tails, digit]

theorem tail_step (w : ℕ → ℤ) (J : ℝ) (hw : ∀ p, |(w p : ℝ)| ≤ J) (n : ℕ) :
    tails w (n+1) = 2 * tails w n - (digit w (n+1) : ℝ) := by
  unfold tails
  rw [(tails_sum w J hw n).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  have h : ∀ k, (digit w (n+1+(k+1)) : ℝ) * bin (k+1) =
      2 * ((digit w (n+(k+1+1)) : ℝ) * bin (k+1+1)) := by
    intro k; rw [show n+1+(k+1) = n+(k+1+1) by omega, bin, bin, pow_succ _ (k+1)]; ring
  rw [funext h]
  simp only [bin, pow_one, Nat.zero_add]; ring

theorem integral_tails (w : ℕ → ℤ) (J : ℝ) (hw : ∀ p, |(w p : ℝ)| ≤ J)
    (hs : Integral (series (fun p => (w p : ℝ)))) (n : ℕ) :
    Integral (tails w n) := by
  induction n with
  | zero => rwa [tail_zero w J hw]
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    use 2*z - digit w (n+1)
    rw [tail_step w J hw, hz]; push_cast; rfl

theorem digit_prime (w : ℕ → ℤ) (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) :
    digit w (p*m) = digit w m + w p - (if p^2 ∣ p*m then w p else 0) := by
  rw [digit, Nat.primeFactors_mul hp.ne_zero hm, hp.primeFactors, singleton_union,
    pow_two]
  simp only [Nat.mul_dvd_mul_iff_left hp.pos]
  by_cases h : p ∣ m
  · have ht := Nat.mem_primeFactors.mpr ⟨hp,h,hm⟩
    rw [insert_eq_of_mem ht, ite_eq_left h, add_sub_cancel_right, digit]
  · have ht : p ∉ m.primeFactors := fun hv => h (Nat.dvd_of_mem_primeFactors hv)
    rw [sum_insert ht, ite_eq_right h, sub_zero, digit, add_comm]

end PrimeLambert
