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

theorem has_linear (b : ℕ) (hb : 2 ≤ b) (u v : ℝ) :
    HasSum (term b u v) (u * A b + v * B b) := by sorry

theorem irrational_integer (b : ℕ) (hb : 2 ≤ b) (u v : ℤ) (hne : u ≠ 0 ∨ v ≠ 0) :
    Irrational ((u : ℝ) * A b + (v : ℝ) * B b) := by sorry

theorem irrational_linear (b : ℕ) (hb : 2 ≤ b) (u v : ℚ) (hne : u ≠ 0 ∨ v ≠ 0) :
    Irrational ((u : ℝ) * A b + (v : ℝ) * B b) := by sorry

theorem independent (b : ℕ) (hb : 2 ≤ b) (r u v : ℚ)
    (h : (r : ℝ) + u * A b + v * B b = 0) : r = 0 ∧ u = 0 ∧ v = 0 := by sorry

theorem irrational_shift (b : ℕ) (hb : 2 ≤ b) (r : ℚ) :
    Irrational (∑' k : ℕ, ((2 * (k : ℝ) + 1)^2 - (r : ℝ)) / ((b : ℝ)^(2*k+1)-1)) := by sorry

theorem square_two : Irrational (B 2) := by sorry

end OddLambert
