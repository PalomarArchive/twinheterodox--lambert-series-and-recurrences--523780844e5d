module

public import HigherLucas.Rank
public import HigherLucas.Center
public import Mathlib.Analysis.Real.Pi.Bounds
public import WeightedLucas.Basic

@[expose] public section
noncomputable section
namespace HigherLucas
open Real Filter Finset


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

end HigherLucas
