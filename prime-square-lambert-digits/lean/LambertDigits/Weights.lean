module

public import LambertDigits.Numbers

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset

namespace Digits

def small (f : ℕ → ℕ) := spread 9 (shift 9) (spread 4 (shift 4) f)

def profile (u : Bool) (j : ℕ) := (bitStep 14)^[j] (small (score u))

theorem amount_eq (r : ℕ → ℕ) (n : ℕ) :
    amount r n = factor radix n r := by
  induction n with
  | zero => simp [factor,amount]
  | succ n ih => rw [amount,ih,factor,factor,sum_range_succ]

theorem profile_period (u : Bool) (j : ℕ) : periodic width (profile u j) :=
  (((score_period u).spread' 4 (shift 4)).spread' 9 (shift 9)).bits 14 j

theorem profile_le (u : Bool) (j i : ℕ) :
    profile u j i ≤ 14^j * (9 * (4 * (2*width))) := by
  induction j generalizing i with
  | zero =>
    rw [pow_zero,one_mul]
    exact spread_bound (spread_bound (score_bound u) 4 (shift 4)) 9 (shift 9) i
  | succ j ih =>
    rw [profile,Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact spread_bound ih 14 _ _

theorem profile_small (u : Bool) (j : ℕ) (hj : j < 8) (i : ℕ) :
    profile u j i < radix - 1 :=
  (profile_le u j i).trans_lt ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (show 0 < 14 by decide) (show j ≤ 7 by omega))).trans_lt (by decide))

theorem profile_mod (u : Bool) (j : ℕ) :
    pack radix width (profile u j) ≡ tick^[j] (initial u) [MOD cycleSize radix width] := by
  have hb : 2 ≤ radix := by decide
  have hm : 0 < width := by decide
  induction j with
  | zero =>
    have hh := pack_spread 4 (shift 4) hb hm (score_period u)
    rw [score_pack,← amount_eq] at hh
    have hr := hh.trans (fold_mod _).symm
    have hs := pack_spread 9 (shift 9) hb hm ((score_period u).spread' 4 (shift 4))
    rw [← amount_eq] at hs
    exact (hs.trans (hr.mul_left _)).trans (fold_mod _).symm
  | succ j ih =>
    have he := pack_spread 14 (fun i => 2^i) hb hm (profile_period u j)
    rw [← amount_eq] at he
    rw [profile,Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (he.trans (ih.mul_left _)).trans (fold_mod _).symm

theorem checkList_get (ns : List ℕ) (a j : ℕ) (hj : j < ns.length) (hc : checkList ns a) :
    tick^[j] a < cycleSize radix width ∧ readTop (tick^[j] a) = ns.getD j 0 := by
  induction ns generalizing a j with
  | nil => simp at hj
  | cons n ns ih =>
    simp only [checkList,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    cases j with
    | zero => exact hc.1
    | succ j =>
      rw [List.getD_cons_succ,Function.iterate_succ_apply]
      exact ih _ _ (Nat.lt_of_succ_lt_succ hj) hc.2

set_option exponentiation.threshold 1048576 in
theorem profile_value (u : Bool) (j : ℕ) (hj : j < 8) :
    profile u j 0 = (numbers u).getD j 0 := by
  have hl : (numbers u).length = 8 := by cases u <;> rfl
  obtain ⟨hs,hv⟩ := checkList_get _ _ j (hl.symm ▸ hj) (validated u)
  rw [extract (by decide) (by decide) (profile_small u j hj) (profile_mod u j),
      Nat.mod_eq_of_lt hs,← hv,readTop,Nat.shiftRight_eq_div_pow]
  exact congrArg (fun v => tick^[j] (initial u) / v) (Nat.pow_mul 2 64 (width-1)).symm

end Digits
end LambertDigits
