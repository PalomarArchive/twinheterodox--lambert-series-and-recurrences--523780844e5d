module

public import FormPrimes.Power.Weights

@[expose] public section
noncomputable section
namespace PowerClasses.Sieve
open Finset Real
open scoped Classical

variable {D S : Finset ℕ} {A : ℝ} {d f : ℕ}

theorem weight_le_power (hA : 1 ≤ A) :
    ∃ k : ℕ, ∀ d : ℕ, 0 < d → weight A d ≤ (#d.divisors : ℝ)^k := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt A (by norm_num : (1:ℝ)<2)
  refine ⟨k,fun d hd => ?_⟩
  unfold weight
  refine le_trans (pow_le_pow_left₀ (by linarith) hk.le _) ?_
  rw [← pow_mul,mul_comm k,pow_mul]
  exact pow_le_pow_left₀ (by unfold penalty; positivity) (penalty_le hd.ne') _

theorem weight_count (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : ℕ, 0 < f →
      ∑ d ∈ f.divisors, weight A d ≤ C*(f:ℝ)^(1/4:ℝ) := by
  obtain ⟨k,hk⟩ := weight_le_power hA
  obtain ⟨C,hC,h⟩ := divisor_moment ((k+1)*4)
  have hc : 1 ≤ 2*C := by linarith
  refine ⟨2*C,hc,fun f hf => ?_⟩
  have h1 : (1:ℝ) ≤ f := by exact_mod_cast hf
  calc
    _ ≤ ∑ _ ∈ f.divisors, (#f.divisors : ℝ)^k := by
      refine sum_le_sum fun d hd => (hk d (Nat.pos_of_mem_divisors hd)).trans ?_
      have hs : d.divisors ⊆ f.divisors := fun e he =>
        Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp he).1.trans (Nat.mem_divisors.mp hd).1,hf.ne'⟩
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast card_le_card hs) _
    _ = (#f.divisors : ℝ)^(k+1) := by rw [sum_const,nsmul_eq_mul,pow_succ']
    _ ≤ _ := by
      have hp : 0 < 2*C := by linarith
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
      rw [← pow_mul,mul_pow,← rpow_mul_natCast (by positivity),
          show (1 / 4 : ℝ) * ↑(4:ℕ) = 1 by norm_num,rpow_one]
      refine (h f).trans (le_trans ?_
        (mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by decide : (4:ℕ) ≠ 0)) (by positivity)))
      nlinarith

theorem lift_cost (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : ℕ, 0 < f →
      ∑ d ∈ f.divisors, (weight A d / d) / √(↑(f/d:ℕ) : ℝ) ≤ C/(f:ℝ)^(1/4:ℝ) := by
  obtain ⟨C,hC,h⟩ := weight_count hA
  refine ⟨C,hC,fun f hf => ?_⟩
  have h1 : 0 < (f:ℝ) := by positivity
  calc
    _ ≤ ∑ d ∈ f.divisors, weight A d / √(f:ℝ) := by
      apply sum_le_sum
      intro d hd
      have hh : (1:ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors hd
      have he : (d:ℝ) * ↑(f/d:ℕ) = f := by exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      rw [← div_mul_eq_div_div]
      apply div_le_div_of_nonneg_left (by unfold weight; exact pow_nonneg (by linarith) _)
        (by positivity)
      nth_rw 1 [← he]
      rw [Real.sqrt_mul (by positivity)]
      exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨by linarith,by nlinarith⟩) (by positivity)
    _ = (∑ d ∈ f.divisors, weight A d) / √(f:ℝ) := by rw [sum_div]
    _ ≤ C*(f:ℝ)^(1/4:ℝ) / √(f:ℝ) := div_le_div_of_nonneg_right (h f hf) (by positivity)
    _ = _ := by
      rw [Real.sqrt_eq_rpow,show (1/2:ℝ)=1/4+1/4 by norm_num,rpow_add h1]
      have := rpow_pos_of_pos h1 (1/4:ℝ)
      field_simp

end PowerClasses.Sieve
