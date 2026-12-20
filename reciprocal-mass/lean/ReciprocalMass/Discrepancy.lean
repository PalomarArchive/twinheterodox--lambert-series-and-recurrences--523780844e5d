module

public import ReciprocalMass.Primes

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real
open scoped Classical

variable {S : Finset ℕ} {J Y L M R : ℕ} {t : ℝ}

theorem factor_le (h : indices J Y S) :
    (roots J Y).factor S ≤ exp (4*J * ∑ p ∈ S, 1/(p:ℝ)) := by
  rw [mul_sum,exp_sum]
  refine prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
  obtain ⟨hp',_,hy⟩ := h p hp
  have hx := mul_le_mul_of_nonneg_left (roots_card J hp' hy) (by norm_num : (0:ℝ) ≤ 4)
  rw [← mul_div_assoc,← mul_div_assoc] at hx
  rw [mul_one_div,add_comm]
  exact (add_le_add_left hx _).trans (add_one_le_exp _)

theorem cost_le (h : indices J Y S) (hy : 3 ≤ Y) :
    Table.cost S Y ≤ (Y:ℝ)^3 := by
  have hs : S ⊆ Icc 1 Y := fun p hp => mem_Icc.mpr ⟨(h _ hp).1.one_le,(h _ hp).2.2⟩
  have hc : (#S:ℝ) ≤ Y := by exact_mod_cast (card_le_card hs).trans (by simp)
  have hy' : (3:ℝ) ≤ Y := by exact_mod_cast hy
  unfold Table.cost
  have h₁ : 1 ≤ (Y:ℝ)^2 := one_le_pow₀ (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) Y),
    mul_le_mul_of_nonneg_right hy' (sq_nonneg (Y:ℝ))]

theorem factor_discount (hi : indices J Y S) (ht : 1000 ≤ t) (hj : (J:ℝ) ≤ t)
    (hy : (Y:ℝ) ≤ exp (exp t)) :
    (roots J Y).factor S * (1/2)^⌈t^3⌉₊ ≤ exp (-2*t) := by
  have ht' : 0 ≤ t := by linarith
  have hp : ∑ p ∈ S, 1/(p:ℝ) ≤ 10*t := by
    have hb := prime_sum (S := S) (one_le_exp ht') fun p h =>
      ⟨(hi _ h).1,(show (p:ℝ) ≤ Y by exact_mod_cast (hi _ h).2.2).trans hy⟩
    rw [log_exp] at hb
    linarith
  refine le_trans (mul_le_mul_of_nonneg_right (factor_le hi) (by positivity)) ?_
  rw [show (1:ℝ)/2 = exp (-log 2) by rw [exp_neg,exp_log (by norm_num),one_div],
    ← exp_nat_mul,← exp_add,exp_le_exp]
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 4))
    hp (by positivity) (by positivity)
  have h₂ := mul_le_mul (Nat.le_ceil (t^3)) (by linarith [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2)
    (by norm_num) (by positivity)
  nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_right ht (sq_nonneg t),ht,
    mul_le_mul_of_nonneg_right ht ht']

def Room (t : ℝ) (Y R M : ℕ) := exp (t^5 * log Y / 8) ≤ (R:ℝ)/M

theorem cost_discount (hi : indices J Y S) (ht : 1000 ≤ t) (hy : 3 ≤ Y)
    (hr : Room t Y R M) :
    (Table.cost S Y)^⌈t^3⌉₊ ≤ (R:ℝ)/M * exp (-2*t) := by
  have ht' : 1 ≤ t := by linarith
  have hx : 0 < t := by linarith
  have hy' : (3:ℝ) ≤ Y := by exact_mod_cast hy
  have hl : 1 ≤ log Y := (le_log_iff_exp_le (by positivity)).mpr (by linarith [exp_one_lt_d9])
  have hl' : 0 < log Y := by linarith
  refine le_trans (pow_le_pow_left₀ (zero_le_one.trans (Table.cost_ge S (by positivity)))
    (cost_le hi hy) _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (exp_pos _).le)
  rw [← exp_add,← log_le_iff_le_exp (by positivity),log_pow,log_pow]
  have hm : (⌈t^3⌉₊:ℝ) ≤ 2*t^3 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ t^3 by positivity),one_le_pow₀ ht' (n := 3)]
  have he : 100*t^3 ≤ t^5 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 100 ≤ t^2 by nlinarith)
      (show 0 ≤ t^3 by positivity)]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right hm hl'.le,
    mul_le_mul_of_nonneg_right he hl'.le,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ t^3 by positivity),
    le_self_pow₀ ht' (by decide : 3 ≠ 0)]

theorem discrepancy (a : ℕ) (hi : indices J Y S) (ht : 1000 ≤ t) (hj : (J:ℝ) ≤ t)
    (hy : (Y:ℝ) ≤ exp (exp t)) (hy' : 3 ≤ Y) (hl : Complete L Y)
    (hr : Room t Y R M) (hm : 0 < M) (hc : ∀ p ∈ S, M.Coprime p)
    {E : Rules} (hf : Fits J Y E S) :
    |test R M a (avoid E) - (R:ℝ)/M * V L E| ≤ (R:ℝ)/M * exp (-t) := by
  refine le_trans (Table.transfer R a ⌈t^3⌉₊ hl.1 (by positivity)
    (roots_legal hi hl) hm (period_coprime J Y hc) (avoid_unit _) hf.observes) ?_
  rw [Table.limit,mul_assoc]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (factor_discount hi ht hj hy)
    (by positivity)) (cost_discount hi ht hy' hr)) ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : 2 ≤ exp t := by linarith [add_one_le_exp t]
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
    (by rw [← exp_add,show t + -2*t = -t by ring])

end ReciprocalMass.Sieve
