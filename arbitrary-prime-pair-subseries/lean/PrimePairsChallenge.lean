module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace PrimePairs
open scoped Classical

def lambert (b : ℕ) (E : Set ℕ) : ℝ :=
  ∑' n : ℕ, if n ∈ E then 1/((b:ℝ)^n-1) else 0

def Graph (E : Set ℕ) : Prop :=
  ∀ m ∈ E, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m = p*q

def pairSet (A : Set (ℕ × ℕ)) :=
  ∀ x ∈ A, Nat.Prime x.1 ∧ Nat.Prime x.2 ∧ x.1 < x.2

def pairSum (b : ℕ) (A : Set (ℕ × ℕ)) : ℝ :=
  ∑' x : A, 1/((b:ℝ)^(x.val.1*x.val.2)-1)

theorem irrational {E : Set ℕ} (h : Graph E) (hi : E.Infinite) {b : ℕ} (hb : 2 ≤ b) :
    Irrational (lambert b E) := by sorry

theorem product_injective {A : Set (ℕ × ℕ)} (ha : pairSet A) :
    Set.InjOn (fun x : ℕ × ℕ => x.1*x.2) A := by sorry

theorem pairIrrational {A : Set (ℕ × ℕ)} (ha : pairSet A) (hi : A.Infinite) {b : ℕ}
    (hb : 2 ≤ b) : Irrational (pairSum b A) := by sorry

theorem baseTwo {E : Set ℕ} (h : Graph E) (hi : E.Infinite) :
    Irrational (lambert 2 E) := by sorry

end PrimePairs
