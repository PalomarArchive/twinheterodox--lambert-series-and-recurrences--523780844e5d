module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace ReciprocalMass

/-- Coefficient at n after grouping the dilates with indices in S. -/
def grouped (A : ℕ → Prop) [DecidablePred A] (S : Finset ℕ) (c : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ S, if j ∣ n ∧ A (n/j) then c j else 0

def NewPrimes (A : ℕ → Prop) : Prop :=
  ∀ B : ℕ, ∃ d p : ℕ, A d ∧ p.Prime ∧ B < p ∧ p ∣ d

/-- The logarithmic blocks with *all* primes and their doubles allowed. -/
def Blocks (d : ℕ) : Prop :=
  (∃ k : ℕ, 3 ≤ k ∧ k ∣ d ∧ (k:ℝ) ≤ Real.log d ∧ Real.log d < (k:ℝ)+1) ∨
    d.Prime ∨ ∃ p : ℕ, p.Prime ∧ d = 2*p

/-- A prime beyond every multiplier isolates a coefficient arbitrarily far out. -/
theorem fresh (A : ℕ → Prop) [DecidablePred A] (h0 : ¬ A 0) (hA : NewPrimes A)
    (S : Finset ℕ) (hs : S.Nonempty) (c : ℕ → ℚ)
    (hc : ∀ j ∈ S, 0 < j ∧ c j ≠ 0) (N : ℕ) :
    ∃ n > N, grouped A S c n ≠ 0 := by
  sorry

/-- No infinite subset of the blocks, even enlarged by primes and their doubles,
admits eventual cancellation after a nontrivial finite rational dilation. -/
theorem blocks (A : ℕ → Prop) [DecidablePred A] (h0 : ¬ A 0)
    (hun : ∀ M : ℕ, ∃ d > M, A d) (ha : ∀ d, A d → Blocks d)
    (S : Finset ℕ) (hs : S.Nonempty) (c : ℕ → ℚ)
    (hc : ∀ j ∈ S, 0 < j ∧ c j ≠ 0) (N : ℕ) :
    ∃ n > N, grouped A S c n ≠ 0 := by
  sorry

end ReciprocalMass
