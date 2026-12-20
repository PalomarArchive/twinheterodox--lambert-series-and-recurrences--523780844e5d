module

public import LambertVariation.Strings

@[expose] public section
noncomputable section
namespace LambertVariation.Mirror
open Finset Filter
open scoped Classical

theorem dimensions (K : ℕ) : 3 ≤ number K ∧
    number K ≤ 2^((height K+1)*(height K*copies K)) := by
  have he (n : ℕ) : (∏ _ : Pos (height K) (copies K), n) = n^(height K*copies K) := by
    simp [Pos]
  rw [number,Fintype.card_pi]
  constructor
  · refine le_trans (b:=2^(height K*copies K)) ?_ ?_
    · refine le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) ?_)
      unfold copies height
      nlinarith
    rw [← he]
    apply Finset.prod_le_prod
    intro i _
    rw [Fintype.card_fin,size]
    have h := Nat.two_pow_pos (i.1.val+1)
    omega
  rw [pow_mul,← he]
  apply Finset.prod_le_prod
  intro i _
  rw [Fintype.card_fin,size,pow_succ 2 (height K)]
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show i.1.val+1 ≤ height K from i.1.isLt)
  have hh := Nat.two_pow_pos (height K)
  omega

set_option exponentiation.threshold 300 in
theorem cheap : ∀ᶠ d : ℕ in atTop, (number (8*d):ℝ)^266 ≤ (2:ℝ)^d := by
  have ht : Tendsto (fun d : ℕ => Nat.log 2 (8*d)) atTop atTop := by
    rw [tendsto_atTop]
    intro a
    filter_upwards [eventually_ge_atTop (2^a)] with d hd
    exact Nat.le_log_of_pow_le (by decide) (by omega)
  filter_upwards [ht.eventually (Sieve.poly_small 4000000 3 (by decide : 2 ≤ 2)),
    ht.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with d hd hl h1
  let n := Nat.log 2 (8*d)
  have hp : 4000000*n^3 < 2^n := by exact_mod_cast hd
  have hl' : 1 ≤ n := hl
  have hm : 2^n ≤ 8*d := Nat.pow_log_le_self 2 (by omega)
  have hb := (dimensions (8*d)).2
  have hh : (height (8*d)+1)*(height (8*d)*copies (8*d))*266 ≤ d := by
    have h : (n+1+1)*((n+1)*(64*(n+1)))*266 ≤ (3*n)*((2*n)*(64*(2*n)))*266 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))))
    change (n+1+1)*((n+1)*(64*(n+1)))*266 ≤ d
    exact h.trans (by nlinarith)
  have he := Nat.pow_le_pow_left hb 266
  rw [← pow_mul] at he
  exact_mod_cast he.trans (Nat.pow_le_pow_right (by decide) hh)

theorem few {K j : ℕ} (R : ℕ) (hj : j ∈ Icc 1 K) :
    (K+1)^8*(univ.image (proj (K:=K) R j)).card ≤ number K := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1<2) K
  have h1 : K+1 ≤ 2^height K := h
  have h2 : (K+1)^8 * 7^copies K ≤ 8^copies K := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 8)).trans ?_
    rw [copies,← pow_mul,mul_comm (height K) 8,pow_mul,pow_mul 7,pow_mul 8,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<7) (n:=copies K))
  rw [← mul_assoc,mul_comm (7^copies K)]
  exact (Nat.mul_le_mul_right _ h2).trans (compress R hj)

end LambertVariation.Mirror
