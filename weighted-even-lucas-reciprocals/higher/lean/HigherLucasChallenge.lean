module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.NumberTheory.Real.GoldenRatio

@[expose] public section
noncomputable section
namespace WeightedLucas

def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n+2 => lucas (n+1) + lucas n

end WeightedLucas

namespace HigherLucas
open Real Filter Finset Polynomial
open scoped goldenRatio

noncomputable def valueSpan {ι : Type*} (θ : ι → ℝ) : Submodule ℚ ℝ :=
  Submodule.span ℚ (Set.range θ)

def first (v : ℕ → ℝ) (m : ℕ) (j : Fin (m+1)) := v j.val

noncomputable def rho (v : ℕ → ℝ) (m : ℕ) := Module.finrank ℚ (valueSpan (first v m))

def Forms {ι : Type*} [Fintype ι] (θ : ι → ℝ) (A B : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ L : ι → ℤ,
    (∀ i, |(L i : ℝ)| ≤ exp ((B+ε)*n^2)) ∧
    exp ((-A-ε)*n^2) ≤ |∑ i, (L i : ℝ)*θ i| ∧
    |∑ i, (L i : ℝ)*θ i| ≤ exp ((-A+ε)*n^2)

theorem nesterenko {ι : Type*} [Fintype ι] (θ : ι → ℝ) (zero : ι)
    (hzero : θ zero = 1) (A B : ℝ) (_ha : 0 < A) (hb : 0 < B) (h : Forms θ A B) :
    1 + A/B ≤ (Module.finrank ℚ (valueSpan θ) : ℝ) := by
  sorry

def poleSum (x : ℝ) (n : ℕ) (d : ℕ → ℝ) :=
  ∑ k ∈ range (n+1), (-1:ℝ)^k * x^((1:ℤ)-2*k) * d k

def Residues (x : ℝ) (n e : ℕ) (d d' : ℕ → ℝ) :=
  ∀ k ≤ n, d' (n-k) = -(x^((2:ℤ)*e-2*n+2))*d k

def Presented (x : ℝ) (n e : ℕ) (p p' : ℝ) :=
  ∃ d d' u v, Residues x n e d d' ∧
    p = u + (x^((2:ℤ)*e))⁻¹*v + poleSum x n d ∧
    p' = v + x^((2:ℤ)*e)*u + poleSum x⁻¹ n d'

theorem inversion (x : ℝ) (hx : x ≠ 0) (n e : ℕ) (hn : Odd n)
    (p p' : ℝ) (h : Presented x n e p p') :
    x^e*p = (x⁻¹)^e*p' := by
  sorry

def den (x f : ℝ) (a : ℕ) (k : ℤ) := (a : ℝ) * x^k * f

def centered (x f : ℝ) (a h : ℕ) := (a:ℝ) * (x^h)⁻¹ * ((x-1)*f)

def Clearing (x f g : ℝ) (a : ℕ) (k : ℤ) (p p' : ℝ) :=
  ∃ P : ℤ[X], den x g a k * p = aeval x⁻¹ P ∧ den x⁻¹ f a k * p' = aeval x P

theorem center (x : ℝ) (hx : 0 < x) (hl : x < 1) (t : ℕ) (ht : x+x⁻¹=t)
    (n e : ℕ) (hn : Odd n) (p p' : ℝ) (hp : Presented x n e p p')
    (f g : ℝ) (a h : ℕ) (k : ℤ)
    (hg : (x-1)*f = x^(2*h)*((x⁻¹-1)*g)) (hc : Clearing x f g a k p p') :
    ∃ m : ℤ, centered x f a h * (x^e*p) = m := by
  sorry

/-- b is the reciprocal base. Weight zero denotes the constant coordinate. -/
def value (b : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else
    ∑' i : ℕ, ((i:ℝ)+1)^(2*j-1) / (b^(i+1)+(b^(i+1))⁻¹)

def lucasValue (a j : ℕ) : ℝ :=
  if j = 0 then 1 else
    ∑' i : ℕ, ((i:ℝ)+1)^(2*j-1) / (WeightedLucas.lucas (2*a*(i+1)) : ℝ)

def height (A r : ℝ) := (6*A-2)/π^2 + 2*r/3
def decay (A r : ℝ) := r*(A-2*r) - height A r
def cost (A r : ℝ) := (A+4*r^2)/4 + height A r

/-- Unscaled real data required of an odd-index family. The presentations
and clearing conditions are imposed on both embeddings before any
descent. The last three estimates are on the k² scale, n = 2k+1. -/
def DataAt (b : ℝ) (m r k : ℕ) (δ : ℝ) : Prop :=
  let n := 2*k+1
  let A := (2:ℝ)*m+1
  let w := 4 * log b
  let e := n*(r-1)
  let x := b⁻¹
  let a := (2*m).factorial
  ∃ (p p' : Fin (m+1) → ℝ) (f g : ℝ) (h : ℕ) (l : ℤ),
    (x-1)*f = x^(2*h)*((x⁻¹-1)*g) ∧
    (∀ j, Presented x n e (p j) (p' j) ∧ Clearing x f g a l (p j) (p' j)) ∧
    (exp ((w*height A r-δ)*k^2) ≤ |centered x f a h * x^e| ∧
    |centered x f a h * x^e| ≤ exp ((w*height A r+δ)*k^2)) ∧
    (∀ j, |p j| ≤ exp ((w*((A+4*(r:ℝ)^2)/4)+δ)*k^2)) ∧
    (exp ((-w*r*(A-2*r)-δ)*k^2) ≤ |∑ j, p j * first (value b) m j| ∧
    |∑ j, p j * first (value b) m j| ≤ exp ((-w*r*(A-2*r)+δ)*k^2))

def Inputs (b : ℝ) (m r : ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, DataAt b m r k δ

def Family (b : ℝ) := ∀ m r : ℕ, 1 ≤ r → r ≤ m → Inputs b m r

theorem forms_of_inputs (b : ℝ) (hb : 1 < b) (t : ℕ) (ht : (t:ℝ) = b+b⁻¹)
    (m r : ℕ) (hi : Inputs b m r) :
    Forms (first (value b) m) (4*log b*decay (2*m+1) r) (4*log b*cost (2*m+1) r) := by
  sorry

theorem rank_bound (b : ℝ) (hb : 1 < b) (t : ℕ) (ht : (t:ℝ) = b+b⁻¹)
    (m r : ℕ) (hi : Inputs b m r) (ha : 0 < decay (2*m+1) r) :
    1 + decay (2*m+1) r / cost (2*m+1) r ≤ (rho (value b) m : ℝ) := by
  sorry

theorem rank_three (b : ℝ) (hb : 1 < b) (t : ℕ) (ht : (t:ℝ) = b+b⁻¹)
    (hi : Inputs b 10 3) : 3 ≤ rho (value b) 10 := by
  sorry

theorem triple (b : ℝ) (hb : 1 < b) (t : ℕ) (ht : (t:ℝ) = b+b⁻¹)
    (hi : Inputs b 10 3) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ 10 ∧ LinearIndependent ℚ ![value b j,value b 1,(1:ℝ)] := by
  sorry

theorem asymptotic (b : ℝ) (hb : 1 < b) (t : ℕ) (ht : (t:ℝ) = b+b⁻¹)
    (hf : Family b) (c : ℝ) (hc : c < π/√(π^2+24)) :
    ∀ᶠ m : ℕ in atTop, c < (rho (value b) m:ℝ) / √(2*(m:ℝ)+1) := by
  sorry

theorem infinite (b : ℝ) (hb : 1 < b) (t : ℕ) (ht : (t:ℝ) = b+b⁻¹)
    (hf : Family b) : ¬ Module.Finite ℚ (valueSpan (value b)) := by
  sorry

theorem lucas (a : ℕ) (ha : 1 ≤ a) (hf : Family (φ^(2*a))) :
    (∃ j : ℕ, 2 ≤ j ∧ j ≤ 10 ∧ LinearIndependent ℚ ![lucasValue a j,lucasValue a 1,(1:ℝ)]) ∧
    ¬ Module.Finite ℚ (valueSpan (lucasValue a)) := by
  sorry

end HigherLucas
