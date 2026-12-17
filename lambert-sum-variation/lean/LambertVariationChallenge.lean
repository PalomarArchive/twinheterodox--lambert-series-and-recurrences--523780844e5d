module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace LambertVariation
open Finset

/-- An input T lists the coordinates set to one. M lists the distinct monomial supports. -/
def bit (M : Finset (Finset ℕ)) (T : Finset ℕ) : ℤ :=
  if Even (M.filter (· ⊆ T)).card then 0 else 1

def weight (M : Finset (Finset ℕ)) (E : Finset ℕ) : ℤ :=
  ∑ T ∈ E.powerset, bit M T

/-- The free coordinates are U and the fixed ones are B. -/
def face (M : Finset (Finset ℕ)) (U B : Finset ℕ) : ℤ :=
  ∑ T ∈ U.powerset, bit M (T ∪ B)

/-- A support-sensitive cover, with the joint bound on size and missed coordinates. -/
theorem covering (E : Finset ℕ) (M : Finset (Finset ℕ)) (hm : M ⊆ E.powerset)
    (j : ℕ) (hw : ¬ (2:ℤ)^j ∣ weight M E) :
    ∃ F ⊆ M, F.Nonempty ∧ F.card + (E \ F.biUnion id).card ≤ j := by
  sorry

/-- A cube of at least jk coordinates and weight nonzero modulo 2^j has an odd k-face. -/
theorem odd_face (E : Finset ℕ) (M : Finset (Finset ℕ)) (hm : M ⊆ E.powerset)
    (j k : ℕ) (hk : 0 < k) (hsize : j*k ≤ E.card) (hw : ¬ (2:ℤ)^j ∣ weight M E) :
    ∃ U B : Finset ℕ, U ∪ B ⊆ E ∧ Disjoint U B ∧ U.card = k ∧ ¬ (2:ℤ) ∣ face M U B := by
  sorry

end LambertVariation
