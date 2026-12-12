module

public import SignedSquares.Decay
public import LambertAlgebraic.Residues

@[expose] public section
noncomputable section
namespace SignedSquares
open Polynomial Finset QChi3.Denom
variable {z : ℂ} {r : ℝ} {K a k : ℕ}

open LambertAlgebraic (sep gap gap_ge)

theorem inv_deriv_le (hz : 1 < ‖z‖) (ha : a ∈ Icc 1 K) :
    ‖((derivative (F z K)).eval (z^(3*a)))⁻¹‖ ≤ gap ‖z‖ ^ K := by
  rw [split_F z ha,derivative_mul,eval_add,eval_mul,eval_mul,derivative_sub,derivative_X,
    derivative_C,sub_zero,eval_one,one_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
  simp only [piece,eval_prod,eval_sub,eval_C,eval_X,norm_inv,norm_prod,← prod_inv_distrib]
  calc
    _ ≤ ∏ _j ∈ (Icc 1 K).erase a, gap ‖z‖ := by
      refine prod_le_prod₀ (fun i _ ↦ by positivity) fun i hi ↦ ?_
      have hh := sep hz (a := 3*a) (b := 3*i) (by have := (mem_erase.mp hi).1;omega)
      exact (inv_anti₀ (sub_pos.mpr hz) hh).trans (le_add_of_nonneg_left zero_le_one)
    _ ≤ _ := by
      rw [prod_const,card_erase_of_mem ha,Nat.card_Icc]
      exact pow_le_pow_right₀ (gap_ge hz) (by omega)

theorem norm_nrm (hz : 1 < ‖z‖) (K : ℕ) : ‖nrm z K‖ ≤ ‖z‖^(3*K^2) := by
  simp only [nrm,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  apply pow_le_pow_right₀ hz.le
  have := Nat.div_mul_le_self (K*(K+1)) 2
  nlinarith

theorem linear_bound {M : ℕ} (hm : M ≤ K) (hz : 1 < ‖z‖) (hk : k ≤ 2*K) :
    ‖nrm z M * mLin z M k‖ ≤ (2*gap ‖z‖)^K * ‖z‖^(9*K^2) := by
  have hg := gap_ge hz
  have hu (a : ℕ) (ha : a ∈ Icc 1 M) :
      ‖res z M k a / z^(3*a)‖ ≤ ‖z‖^(6*K^2) * gap ‖z‖^K := by
    rw [norm_div,res,div_eq_mul_inv (z^(3*a*k)),norm_mul,norm_pow,norm_pow]
    refine (div_le_self (by positivity) (one_le_pow₀ hz.le)).trans ?_
    apply mul_le_mul _ ((inv_deriv_le hz ha).trans (pow_le_pow_right₀ hg hm)) (norm_nonneg _) (by positivity)
    apply pow_le_pow_right₀ hz.le
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 3 ((mem_Icc.mp ha).2.trans hm)) hk).trans_eq (by ring)
  have hv : ‖mLin z M k‖ ≤ (2:ℝ)^K * (‖z‖^(6*K^2) * gap ‖z‖^K) := by
    rw [mLin,norm_neg]
    apply (norm_sum_le ..).trans
    apply (sum_le_sum hu).trans
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm.trans K.lt_two_pow_self.le) (by positivity)
  rw [norm_mul]
  refine (mul_le_mul ((norm_nrm hz M).trans (pow_le_pow_right₀ hz.le (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hm 2)))) hv (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,show 9*K^2 = 3*K^2+6*K^2 by ring,pow_add];ring

end SignedSquares
