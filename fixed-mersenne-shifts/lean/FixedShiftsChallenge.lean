module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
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

open MeasureTheory Filter Finset

/-- Every index n represents exponent n + 1. -/
def ordinary : ℕ → Bool := fun _ => false

def used (E D : ℕ → Bool) := {i : ℕ | 2 ≤ i ∧ E i ∧ D i}

def light (E : ℕ → Bool) := Summable (fun i : ℕ => if E i then (1:ℝ)/i else 0)

def through (E : ℕ → Bool) (N : ℕ) := (range N).filter fun n => E n = true

def represents (E : ℕ → Bool) (x : ℚ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ D, {i | D i = true}.Infinite ∧ subsum E D = (x:ℝ)/(↑(2:ℕ):ℝ)^m

def greedy (u : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | j+1 => if u j ≤ greedy u x j then greedy u x j - u j else greedy u x j

theorem almost_every (E : ℕ → Bool) :
    ∀ᵐ x : ℝ, 0 < x → ∀ᶠ m : ℕ in atTop,
      ∃ D, {i | D i = true}.Infinite ∧ subsum E D = x / 2^m := by
  sorry

theorem restore (E D : ℕ → Bool) (h : light E) (q : ℚ) (he : subsum E D = q) :
    (∃ y : ℚ, subsum ordinary D = y) ↔ (used E D).Finite := by
  sorry

/-- The last three targets take the full Lambert series result of Erdős as input. -/
theorem all_rationals (hir : Irrational (∑' a, weight ordinary a)) (b : ℕ)
    (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) :
    ∃ E : ℕ → Bool, (∀ i < b, E i = false) ∧ light E ∧
      (∀ᶠ N in atTop, (#(through E N):ℝ) ≤ g N * Nat.log 2 N) ∧
      ∀ x : ℚ, 0 < x → represents E x := by
  sorry

theorem finite_list (hir : Irrational (∑' a, weight ordinary a)) (b : ℕ) (s : Finset ℚ) :
    ∃ (E : ℕ → Bool) (C : ℕ), (∀ i < b, E i = false) ∧ light E ∧
      (∀ N, #(through E N) ≤ C * Nat.log 2 N) ∧
      ∀ x ∈ s, 0 < x → represents E x := by
  sorry

theorem ordinary_horizon (hir : Irrational (∑' a, weight ordinary a)) (x : ℚ) (hx : 0 < x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ n ≤ ⌊(m:ℝ)^(1+δ)⌋₊,
      greedy (weight ordinary) ((x:ℝ)/2^m) n ≤ ∑' j, weight ordinary (j+n) := by
  sorry

end FixedShifts
