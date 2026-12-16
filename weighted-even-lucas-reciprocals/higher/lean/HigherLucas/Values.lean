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

def directDecay (A r : ℝ) := r*(A-2*r)-7*A/8

def directCost (A r : ℝ) := r^2+5*A/8

end HigherLucas
