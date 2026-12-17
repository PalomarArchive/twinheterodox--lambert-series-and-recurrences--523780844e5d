module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PowerClasses
open Polynomial

/-- Index zero contributes zero regardless of the value of A there. -/
def L (b : ℝ) (A : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if A n then 1 / (b^n - 1) else 0

/-- The common support in one period, for those odd parts with at least one selected level. -/
def Pattern (A : ℕ → Bool) (r : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.range r ∧ 0 ∈ S ∧
  (∀ n : ℕ, 0 < n → A (2^r*n) = A n) ∧
  ∀ t : ℕ, Odd t → ∀ i < r, (A (2^i*t) = true ↔ A t = true ∧ i ∈ S)

/-- With no selected odd exponent the two signs give equal sums. -/
theorem odd_free (b : ℝ) (A : ℕ → Bool) (h : ∀ n : ℕ, Odd n → A n = false) :
    L (-b) A = L b A := by
  sorry

/-- The common polynomial yields a rational relation with coefficient one at the negative base. -/
theorem relation (b : ℝ) (hb : 2 ≤ b) (A : ℕ → Bool) (r : ℕ) (hr : 0 < r)
    (S : Finset ℕ) (h : Pattern A r S) (Q : ℚ[X]) (hq : (∑ i ∈ S, (X:ℚ[X])^i)*Q = 1-X^r) :
    L (-b) A - L b A + 2 * ∑ i ∈ Q.support, (Q.coeff i:ℝ) *
      (L (b^(2^i:ℕ)) A - L ((b^2)^(2^i:ℕ)) A) = 0 := by
  sorry

end PowerClasses
