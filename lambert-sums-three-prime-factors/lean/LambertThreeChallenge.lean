module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Factors
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace PrimePairs
open scoped Classical

def lambert (b : ℕ) (E : Set ℕ) : ℝ :=
  ∑' n : ℕ, if n ∈ E then 1/((b:ℝ)^n-1) else 0

end PrimePairs

namespace LambertThree
open PrimePairs
open scoped Classical

def Rank (E : Set ℕ) : Prop := ∀ x ∈ E, 0 < x ∧ x.primeFactorsList.length ≤ 3

theorem bounded {E : Set ℕ} (h : Rank E) (hi : E.Infinite) {b : ℕ} (hb : 2 ≤ b) :
    Irrational (lambert b E) := by sorry

theorem main {E : Set ℕ} (hi : E.Infinite) (hp : ∀ n ∈ E, 0 < n)
    (he : {n ∈ E | 4 ≤ n.primeFactorsList.length}.Finite) {b : ℕ} (hb : 2 ≤ b) :
    Irrational (lambert b E) := by sorry

theorem counter {E : Set ℕ} (hi : E.Infinite) (hp : ∀ n ∈ E, 0 < n)
    (hq : ∃ q : ℚ, lambert 2 E = (q:ℝ)) :
    {n ∈ E | 4 ≤ n.primeFactorsList.length}.Infinite := by sorry

theorem fixedLength {E : Set ℕ} (hi : E.Infinite) (hp : ∀ n ∈ E, 0 < n)
    {k : ℕ} (hk : k ≤ 3) (hl : ∀ n ∈ E, n.primeFactorsList.length = k)
    {b : ℕ} (hb : 2 ≤ b) : Irrational (lambert b E) := by sorry

end LambertThree
