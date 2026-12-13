module

public import LambertThree.Dense

@[expose] public section
noncomputable section
namespace LambertThree
open Finset PrimePairs
open scoped Classical

variable {E : Set ℕ}

def tower (k : ℕ) := 2^(k^22)

theorem crowded (h : ¬ Summable (E.indicator (fun j => (1:ℝ)/j))) (n : ℕ) :
    ∃ k ≥ n, tower k ^ 172 ≤ ((Iic (2^tower k)).filter (· ∈ E)).card := by
  obtain ⟨t,ht⟩ := PrimeProducts.polynomial_nat 22 (172*2^22+1)
  have hl (k : ℕ) : k ≤ k^22 := Nat.le_self_pow (by decide) _
  have hk (k) : k < tower k := lt_of_le_of_lt (hl k) Nat.lt_two_pow_self
  obtain ⟨k,hk',hc⟩ := shells h (fun k => 2^tower k) (fun k => (hk k).trans Nat.lt_two_pow_self)
    (fun _ _ h => Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left h _))) (n+t+1)
  have hu : (k+1)^22*172+k ≤ tower k := by
    have hm := Nat.pow_le_pow_left (show k+1 ≤ 2*k by omega) 22
    rw [mul_pow] at hm
    exact le_trans (by linarith [hl k] : _ ≤ (172*2^22+1)*k^22)
      ((ht k (by omega)).trans (Nat.pow_le_pow_right (by decide) (hl k)))
  refine ⟨k+1,by omega,le_of_mul_le_mul_right (le_trans ?_ hc) (by positivity : 0 < 2^k)⟩
  unfold tower
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) hu


variable {K H B C : ℕ}

theorem tower_big (_h : 2 ≤ K) : 2^K ≤ tower K :=
  Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)

theorem bits_limit (hk : 256 ≤ K) (j : ℕ) (hj : j < K^2) :
    2*(tower K*(2*(bits (tower K) j+2))) ≤ 2^(K^32) := by
  have hs : 2 ≤ tower K := (show 2 ≤ 2^K by
    have := Nat.lt_two_pow_self (n:=K);omega).trans (tower_big (by omega))
  have h2 := unit hs
  have he := times h2 (times (unit (le_refl (tower K))) (times h2
    (plus hs (le_refl ((tower K)^(level j+80))) h2)))
  refine he.trans ?_
  unfold tower
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hv : 1+(1+(1+(max (level j+80) 1+1))) ≤ K^3 := by
    have ht := Nat.mul_le_mul_left (K^2) hk
    rw [← pow_succ] at ht
    change K^2*256 ≤ K^3 at ht
    unfold level
    omega
  exact (Nat.mul_le_mul_left _ hv).trans (by
    rw [← pow_add]
    exact powers (by omega) (by decide))

end LambertThree
