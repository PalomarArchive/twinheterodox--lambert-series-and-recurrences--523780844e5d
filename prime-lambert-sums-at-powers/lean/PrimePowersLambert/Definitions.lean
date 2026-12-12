module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset
open scoped Classical

def primePart (a : ℕ → ℤ) (p : ℕ) : ℤ := if p.Prime then a p else 0

def atPower (b j : ℕ) (a : ℕ → ℤ) : ℝ :=
  ∑' p, (primePart a p : ℝ) / ((b:ℝ)^(j*p)-1)

def powers (b : ℕ) (I : Finset ℕ) (a : ℕ → ℕ → ℤ) : ℝ :=
  ∑ j ∈ I, atPower b j (a j)

def stops (I : Finset ℕ) (a : ℕ → ℕ → ℤ) : Prop :=
  ∃ N : ℕ, ∀ p > N, Nat.Prime p → ∀ j ∈ I, a j p = 0

def reciprocal (a : ℕ → ℤ) (p : ℕ) : ℝ := if p.Prime ∧ a p ≠ 0 then 1/(p:ℝ) else 0

def active (c : ℕ → ℕ → ℤ) (p : ℕ) : Prop := Nat.Prime p ∧ ∃ k, c p k ≠ 0

def cost (c : ℕ → ℕ → ℤ) (p : ℕ) : ℝ := if active c p then 1/(p:ℝ) else 0

def Regular (D : ℕ) (J : ℝ) (c : ℕ → ℕ → ℤ) : Prop :=
  0 < D ∧ 0 < J ∧ (∀ p k, |(c p k:ℝ)| ≤ J) ∧
  ∀ p i j, i ≡ j [MOD D] → c p i = c p j

def digit (c : ℕ → ℕ → ℤ) (m : ℕ) : ℤ := ∑ p ∈ m.primeFactors, c p m

def tail (r : ℝ) (c : ℕ → ℕ → ℤ) (n : ℕ) : ℝ :=
  ∑' i : ℕ, (digit c (n+(i+1)):ℝ) * r^(i+1)

def whole (x : ℝ) : Prop := ∃ z : ℤ, x = z

def choosePrimes (P : Set ℕ) (p : ℕ) : ℤ := if p ∈ P then 1 else 0

def numerators (b d : ℕ) (a : ℕ → ℕ → ℤ) : ℝ :=
  ∑' p, (∑ i ∈ range d, (primePart (a i) p:ℝ)*((b:ℝ)^p)^i) / ((b:ℝ)^(d*p)-1)

end PrimePowersLambert
