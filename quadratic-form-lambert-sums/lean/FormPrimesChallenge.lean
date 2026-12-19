module

public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Ring

@[expose] public section
namespace FormPrimes

structure Form where
  a : ℤ
  c : ℤ
  d : ℤ

def disc (Q : Form) := Q.c^2 - 4 * Q.a * Q.d

def value (Q : Form) (x y : ℤ) := Q.a * x^2 + Q.c * x * y + Q.d * y^2

/-- Modulus one removes the residue restriction. Primitivity means that every
common divisor of the two coordinates is a unit in the integers. -/
def represents (Q : Form) (prim : Bool) (m r s n : ℤ) : Prop :=
  ∃ x y : ℤ, value Q x y = n ∧ x ≡ r [ZMOD m] ∧ y ≡ s [ZMOD m] ∧
    (prim = true → IsRelPrime x y)

theorem prime_invariance (Q : Form) (p u v m r s n : ℤ) (prim : Bool)
    (hp : Prime p) (hd : ¬p ∣ 2 * disc Q) (h : p = u^2 - disc Q * v^2)
    (hu : u ≡ 1 [ZMOD m]) (hv : v ≡ 0 [ZMOD m]) :
    represents Q prim m r s n ↔ represents Q prim m r s (p*n) := by
  sorry

end FormPrimes
