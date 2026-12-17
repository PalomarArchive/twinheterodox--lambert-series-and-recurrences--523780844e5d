module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace FixedShifts

/-- The digit at position n selects exponent n+1. A change is allowed from exponent 3 on. -/
def weight (E : ℕ → Bool) (n : ℕ) : ℝ :=
  1 / (2^(n+1) - if 2 ≤ n ∧ E n then 2 else 1)

def digit (E D : ℕ → Bool) (n : ℕ) : ℝ := if D n then weight E n else 0

def subsum (E D : ℕ → Bool) : ℝ := ∑' n, digit E D n

/-- Even using every later term cannot compensate for skipping one. -/
theorem gap (E : ℕ → Bool) (n : ℕ) :
    (∑' i : ℕ, weight E (i+(n+1))) < weight E n := by
  sorry

/-- Uniqueness among all finite or infinite selections. -/
theorem unique (E : ℕ → Bool) : Function.Injective (subsum E) := by
  sorry

/-- Every open interval contains a rational missing the first N halvings, even counting m = 0. -/
theorem delay (E : ℕ → Bool) (N : ℕ) (a b : ℝ) (h : a < b) :
    ∃ x : ℚ, a < (x : ℝ) ∧ (x : ℝ) < b ∧
      ∀ m : ℕ, m ≤ N → ∀ D, subsum E D ≠ (x : ℝ) / 2^m := by
  sorry

end FixedShifts
