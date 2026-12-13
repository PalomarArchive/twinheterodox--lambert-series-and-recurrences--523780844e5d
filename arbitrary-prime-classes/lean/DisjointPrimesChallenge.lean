module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset Filter
open scoped Classical
variable {ι : Type}

def separated (C : ι → Set ℕ) : Prop :=
  ∀ i j p, p ∈ C i → p ∈ C j → i=j

def factors (C : ι → Set ℕ) (n : ℕ) (i : ι) :=
  n.primeFactors.filter (fun p ↦ p ∈ C i)

def counts (C : ι → Set ℕ) (n : ℕ) (i : ι) := (factors C n i).card

def layer (C : ι → Set ℕ) (j : ι → ℕ) (n : ℕ) : Prop :=
  Squarefree n ∧ (∀ p ∈ n.primeFactors, ∃ i, p ∈ C i) ∧ counts C n = j

def products (C : ι → Set ℕ) (b : ℕ) (j : ι → ℕ) : ℝ :=
  ∑' m : ℕ, if layer C j m then 1/((b:ℝ)^m - 1) else 0

def primesOnly (C : ι → Set ℕ) := ∀ i, ∀ p ∈ C i, Nat.Prime p

end PrimeClasses

namespace DisjointPrimes
open PrimeClasses Finset
open scoped Classical

variable {ι : Type} {C : ι → Set ℕ}

theorem finiteClasses [Fintype ι] (sep : separated C) (hp : primesOnly C)
    (hi : ∀ i, (C i).Infinite) (b : ℕ) (I : Finset (ι → ℕ)) (q : (ι → ℕ) → ℚ) (r : ℚ)
    (hb : 2 ≤ b) (hj : ∀ j ∈ I, j ≠ 0)
    (h : (r:ℝ) + ∑ j ∈ I, (q j:ℝ)*products C b j = 0) :
    r = 0 ∧ ∀ j ∈ I, q j = 0 := by sorry

theorem allClasses (sep : separated C) (hp : primesOnly C)
    (hi : ∀ i, (C i).Infinite) (b : ℕ) (I : Finset (ι → ℕ)) (q : (ι → ℕ) → ℚ) (r : ℚ)
    (hb : 2 ≤ b) (hj : ∀ j ∈ I, j ≠ 0) (hs : ∀ j ∈ I, (Function.support j).Finite)
    (h : (r:ℝ) + ∑ j ∈ I, (q j:ℝ)*products C b j = 0) :
    r = 0 ∧ ∀ j ∈ I, q j = 0 := by sorry

end DisjointPrimes

namespace DisjointPrimes
open PrimeClasses Finset
open scoped Classical

/-- In one class take the smaller prime first. Across classes use the given class order. -/
def pairs (C : Bool → Set ℕ) (a b : Bool) : Set (ℕ × ℕ) :=
  {t | t.1 ∈ C a ∧ t.2 ∈ C b ∧ (a = b → t.1 < t.2)}

def pattern (a b i : Bool) : ℕ := (if a = i then 1 else 0) + (if b = i then 1 else 0)

variable {C : Bool → Set ℕ} {a b : Bool}

theorem pairIndex (sep : separated C) (hp : primesOnly C) (a b : Bool) :
    Set.BijOn (fun t => t.1*t.2) (pairs C a b) {n | layer C (pattern a b) n} := by sorry

theorem pairSum (sep : separated C) (hp : primesOnly C) (a b : Bool) :
    (∑' t : pairs C a b, 1/((2:ℝ)^(t.val.1*t.val.2)-1)) = products C 2 (pattern a b) := by sorry

end DisjointPrimes

namespace DisjointPrimes
open PrimeClasses Finset
open scoped Classical

def same (R : Set ℕ) : ℝ :=
  ∑' t : {t : ℕ × ℕ | t.1 ∈ R ∧ t.2 ∈ R ∧ t.1 < t.2}, 1/((2:ℝ)^(t.val.1*t.val.2)-1)

def mixed (R B : Set ℕ) : ℝ :=
  ∑' t : {t : ℕ × ℕ | t.1 ∈ R ∧ t.2 ∈ B}, 1/((2:ℝ)^(t.val.1*t.val.2)-1)

variable {R B : Set ℕ}

theorem twoColors (disj : Disjoint R B) (hr : ∀ p ∈ R, Nat.Prime p)
    (hb : ∀ p ∈ B, Nat.Prime p) (hir : R.Infinite) (hib : B.Infinite)
    (r x y z : ℚ) (h : (r:ℝ) + x * same R + y * mixed R B + z * same B = 0) :
    r = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by sorry

theorem mixedIrrational (disj : Disjoint R B) (hr : ∀ p ∈ R, Nat.Prime p)
    (hb : ∀ p ∈ B, Nat.Prime p) (hir : R.Infinite) (hib : B.Infinite) :
    Irrational (mixed R B) := by sorry

end DisjointPrimes
