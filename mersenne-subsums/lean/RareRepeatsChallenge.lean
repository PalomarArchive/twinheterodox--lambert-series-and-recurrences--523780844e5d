module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace RareRepeats
open Real Filter Topology

/-- The series starts at one. The formal term at zero vanishes. -/
def w (n : ℕ) : ℝ := 1 / (2^n - 1)

def digit (A : ℕ → Bool) (n : ℕ) : ℝ := if A n then w n else 0

def subsum (A : ℕ → Bool) : ℝ := ∑' n, digit A n

/-- A selects first copies and B selects second copies. The common cutoff is H.
The spacing of consecutive repeats is equivalently a bound for all later repeats. -/
def Covers (E : ℕ → Bool) (η : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ H : ℕ, ∀ m k : ℕ, 0 < (m : ℝ) / 2^k → (m : ℝ) / 2^k < ε →
    ∃ A B : ℕ → Bool, (m : ℝ) / 2^k = subsum A + subsum B ∧
      (∀ i, B i = true → A i = true) ∧
      ∀ i, H ≤ i → B i = true → E i = true ∧
        ∀ j, i < j → B j = true → (i : ℝ) ^ (1 + η) < (j : ℝ)

def count (E : ℕ → Bool) (n m : ℕ) : ℕ :=
  ((Finset.Ioc n m).filter (fun i => E i = true)).card

/-- A closed subinterval of length s²/8192 stays that far from an arbitrary
translate of the complete set of ordinary Mersenne subsums. -/
theorem hole (a s u : ℝ) (hs : 0 < s) (hu : s ≤ 1) :
    ∃ b : ℝ, a ≤ b ∧ b + s^2/8192 ≤ a + s ∧
      ∀ x ∈ Set.Icc b (b+s^2/8192), ∀ A : ℕ → Bool, s^2/8192 ≤ |x - (u + subsum A)| := by
  sorry

/-- The local lower bound with arbitrarily small extra loss beyond one. -/
theorem local_bound (η : ℝ) (hp : 0 < η) (E : ℕ → Bool) (hc : Covers E η)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, η * logb 2 n - 1 - δ ≤ (count E n (2*n) : ℝ) := by
  sorry

/-- The common list needs a quadratic number of opportunities in log base two.
The coefficient of the linear error depends only on the spacing exponent. -/
theorem total_bound (η : ℝ) (hp : 0 < η) (E : ℕ → Bool) (hc : Covers E η) :
    ∀ᶠ X : ℝ in atTop,
      η / 2 * (logb 2 X)^2 - (3+3*η/2) * logb 2 X ≤ (count E 0 ⌊X⌋₊ : ℝ) := by
  sorry

end RareRepeats
