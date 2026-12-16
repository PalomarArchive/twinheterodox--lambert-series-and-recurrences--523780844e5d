module

public import SignedPairs.Limit
public import PrimeWords.Scaling

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords

def repeatCount (b g : ℕ) := 3*(b+6*g+4)
def exponent (b g : ℕ) := (7*g+6)*repeatCount b g*(4*g)+4*g

theorem enough (b g : ℕ) :
    (b*(4*g))*(12^g*(4*g))*3^repeatCount b g < 4^repeatCount b g := by
  let n := b+6*g+4
  have hn : 0 < n := by unfold n;omega
  have hs : (b*(4*g))*(12^g*(4*g)) ≤ 2^n := by
    calc
      _ ≤ (2^b*(4*2^g))*(16^g*(4*2^g)) := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=b)).le
          (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=g)).le))
        (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
          (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=g)).le))
      _ = 2^n := by
        unfold n
        rw [pow_add,pow_add,pow_mul]
        rw [show (2:ℕ)^6 = 16*2^2 by decide,mul_pow,← pow_mul,mul_comm 2 g,pow_mul]
        ring
  apply (Nat.mul_le_mul_right _ hs).trans_lt
  change 2^n * 3^(3*n) < 4^(3*n)
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_lt_pow_left (by decide) hn.ne'

theorem breadth (b g : ℕ) :
    lengthD g (repeatCount b g)*12^g ≤ 2^exponent b g := by
  have hw : 4*width g ≤ 2^(7*g+6) := by
    have hh := Nat.lt_two_pow_self (n:=g)
    unfold width
    rw [pow_add,show 7*g=6*g+g by ring,pow_add,pow_mul]
    exact (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (64^g)
      (show 8*g+1 ≤ 16*2^g by omega))).trans (le_of_eq (by ring))
  unfold lengthD exponent
  rw [pow_add,pow_mul 2 ((7*g+6)*repeatCount b g),pow_mul 2 (7*g+6),pow_mul 2 4 g]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left hw _) _)
    (Nat.pow_le_pow_left (by decide) _)

theorem span_le (b c g n d : ℕ) (hn : 0 < n) (hg : g ≤ d*n) :
    Grid.span (exponent b g) c (4*g) ≤ Grid.span (exponent b d) c (4*d)*n^3 := by
  have h₁ : 7*g+6 ≤ (7*d+6)*n := by nlinarith
  have h₂ : repeatCount b g ≤ repeatCount b d*n := by
    unfold repeatCount
    nlinarith
  have h₃ : 4*g ≤ 4*d*n := by linarith
  have h₄ : n ≤ n^3 := Nat.le_self_pow (by decide) n
  have h₅ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
  have h₆ := h₃.trans (Nat.mul_le_mul_left (4*d) h₄)
  unfold Grid.span exponent
  linarith only [h₅,h₆,show 1 ≤ n^3 from Nat.le_trans hn h₄,
    show c ≤ c*n^3 from Nat.le_mul_of_pos_right _ (pow_pos hn _)]

theorem cost_le (b c C g n d : ℕ) (hn : 0 < n) (hg : g ≤ d*n) :
    (Grid.cost C (exponent b g) c (4*g):ℝ) ≤
      (Grid.cost C (exponent b d) c (4*d):ℝ)*(n:ℝ)^6 := by
  norm_cast
  apply (Nat.mul_le_mul_left (2*C)
    (Nat.pow_le_pow_left (span_le b c g n d hn hg) 2)).trans
  unfold Grid.cost
  rw [mul_pow,← pow_mul,← mul_assoc]

end SignedPairs
