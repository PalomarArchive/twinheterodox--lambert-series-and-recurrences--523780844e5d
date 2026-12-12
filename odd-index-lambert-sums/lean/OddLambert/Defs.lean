module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace OddLambert
open Finset

def term (b : ℕ) (u v : ℝ) (k : ℕ) : ℝ :=
  (u + v * (2 * (k : ℝ) + 1)^2) / ((b : ℝ)^(2*k+1) - 1)

def A (b : ℕ) := ∑' k : ℕ, 1 / ((b : ℝ)^(2*k+1) - 1)
def B (b : ℕ) := ∑' k : ℕ, (2 * (k : ℝ) + 1)^2 / ((b : ℝ)^(2*k+1) - 1)

end OddLambert
