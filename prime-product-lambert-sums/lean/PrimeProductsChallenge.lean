module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset Polynomial
open scoped Classical

def layer (j m : ℕ) : Prop := Squarefree m ∧ m.primeFactors.card = j

def products (b j : ℕ) : ℝ :=
  ∑' m : ℕ, if layer j m then 1/((b:ℝ)^m - 1) else 0

def binomTerm (r : ℝ) (j i : ℕ) : ℝ :=
  ((i+1).primeFactors.card.choose j : ℝ)*r^(i+1)

def polynomialTerm (b : ℕ) (P : ℚ[X]) (k : ℕ) : ℝ :=
  (↑(P.eval ((k+1).primeFactors.card:ℚ) : ℚ) : ℝ)*((b:ℝ)⁻¹)^(k+1)

theorem coefficient (n j : ℕ) (hn : n ≠ 0) :
    (n.divisors.filter (layer j)).card = n.primeFactors.card.choose j := by sorry

theorem convergence (b j : ℕ) (hb : 2 ≤ b) :
    Summable (fun m => if layer j m then 1/((b:ℝ)^m-1) else 0) ∧
      Summable (binomTerm (b:ℝ)⁻¹ j) := by sorry

theorem expansion (b j : ℕ) (hb : 2 ≤ b) :
    products b j = ∑' i, binomTerm (b:ℝ)⁻¹ j i := by sorry

theorem independent (b : ℕ) (I : Finset ℕ) (q : ℕ → ℚ) (r : ℚ)
    (hb : 2 ≤ b) (hi : ∀ j ∈ I, 0 < j)
    (h : (r:ℝ) + ∑ j ∈ I, (q j:ℝ)*products b j = 0) :
    r = 0 ∧ ∀ j ∈ I, q j = 0 := by sorry

theorem pairs_sub_prime (b : ℕ) (c : ℚ) (hb : 2 ≤ b) :
    Irrational (products b 2 - (c:ℝ)*products b 1) := by sorry

theorem pairs (b : ℕ) (hb : 2 ≤ b) : Irrational (products b 2) := by sorry

theorem polynomial_irrational (b : ℕ) (P : ℚ[X]) (hb : 2 ≤ b) (hp : 0 < P.natDegree) :
    Irrational (∑' k, polynomialTerm b P k) := by sorry

end PrimeProducts
