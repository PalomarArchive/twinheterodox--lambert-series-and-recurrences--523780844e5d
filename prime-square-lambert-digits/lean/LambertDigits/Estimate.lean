module

public import LambertDigits.Mean

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset MeasureTheory

namespace Digits

theorem sampled_mean (u : Bool) (a : ℕ) (hc : a * vol ≤ 1000000 * computed u) :
    (a:ℝ)/1000000 ≤ (∑ i ∈ range (period primes),
      (score u (offset primes i):ℝ)/width) / period primes := by
  have he := hc.trans (Nat.mul_le_mul_left 1000000 (prime_offsets combined_correct u))
  simp only [draw,spread,zero_add,← volume_eq] at he
  exact score_mean _ a prime_valid.pos (fun i => score u (offset primes i)) he

theorem complement (N : ℕ) (h : 0 < N) (f : ℕ → ℝ) :
    (∑ i ∈ range N, (1 - f i)) / N = 1 - (∑ i ∈ range N, f i) / N := by
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,sub_div,div_self (by positivity)]

theorem corrected (N : ℕ) (h : 0 < N) (f g : ℕ → ℝ) :
    (∑ i ∈ range N, (f i + 1 - g i)) / N =
      (∑ i ∈ range N, f i) / N + 1 - (∑ i ∈ range N, g i) / N := by
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,sub_div,add_div,
    div_self (by positivity)]

theorem mean_upper : 614949/1000000 ≤ 1 - ∫ x, Int.fract (grid 14 cutoff x) ∂uniform := by
  rw [grid_mean,← complement _ prime_valid.pos (fun i => Int.fract ((offset primes i:ℝ)/width))]
  simp_rw [← high_score]
  exact_mod_cast sampled_mean true 614949 checked_counts.1

theorem mean_lower : 1384813/1000000 ≤ (∫ x, Int.fract (grid 14 cutoff x) ∂uniform)
    + 1 - ∫ x, wrap (465/16384) (grid 14 cutoff x) ∂uniform := by
  rw [grid_mean,grid_mean,← corrected _ prime_valid.pos
    (fun i => Int.fract ((offset primes i:ℝ)/width))
    (fun i => wrap (465/16384) ((offset primes i:ℝ)/width))]
  simp_rw [← low_score]
  exact_mod_cast sampled_mean false 1384813 checked_counts.2

end Digits
end LambertDigits
