module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Nat.Log

@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts

/-- Zero marks an omitted exponent. A positive digit is the shift in the denominator. -/
def value (n : ℕ) (b : ℝ) : ℝ := if b = 0 then 0 else 1 / (2 ^ n - b)

def ordinary (n : ℕ) : ℝ := 1 / (2 ^ n - 1)

def tail (n : ℕ) : ℝ := ∑' i : ℕ, ordinary (i + (n+1))

/-- Index zero can only be omitted since any nonzero shift must lie in [1,2^n). -/
def Expansion (x : ℝ) (u : ℕ → ℝ) : Prop :=
  (∀ n, u n = 0 ∨ (1 ≤ u n ∧ u n < 2 ^ n)) ∧
  (∀ N : ℕ, ∃ n ≥ N, u n ≠ 0) ∧
  HasSum (fun n => value n (u n)) x

def Doubles (u : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i < j → 1 < u i → 1 < u j → 2*i ≤ j

/-- The specific rational targets used to test the shift bound. -/
def gap (n : ℕ) : ℝ := ordinary n - 1 / 8 ^ n

def z (n : ℕ) : ℝ := (1/2 : ℝ) ^ n

def Admissible (x : ℝ) (u : ℕ → ℝ) : Prop :=
  Expansion x u ∧ (∀ n, u n = 0 ∨ u n = 1 ∨ u n = 4) ∧
    ∀ i j : ℕ, i < j → u i = 4 → u j = 4 → 2*i - 1 ≤ j

def count (u : ℕ → ℝ) (X : ℕ) : ℕ :=
  ((Finset.range (X+1)).filter (fun i => 1 < u i)).card

def Uniform (B : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ F : ℕ → ℕ, (∀ m : ℕ, ∀ᶠ X in atTop, m * F X ≤ X) ∧
    ∀ x : ℝ, 0 < x → x ≤ ε → ∃ u : ℕ → ℝ,
      Expansion x u ∧ (∀ n, u n ≤ B) ∧ ∀ X, count u X ≤ F X

/-- Theorem 1(i) and the construction in Section 3 for 11/3 ≤ b ≤ 4. -/
theorem doubling {x b : ℝ} (hx : (0 < x ∧ x ≤ tail 3) ∨ x = 1/2)
    (lo : 11/3 ≤ b) (hi : b ≤ 4) :
    ∃ u : ℕ → ℝ, Expansion x u ∧ (∀ n, u n = 0 ∨ u n = 1 ∨ u n = b) ∧ Doubles u := by
  sorry

/-- Theorem 1(ii), including uniqueness under the relaxed spacing rule. -/
theorem unique_doubling (s : ℕ) (hs : 5 ≤ s) :
    ∃ x : ℝ, 2 * z s ≤ x ∧ x ≤ ordinary (s-1) ∧
      ∃ u : ℕ → ℝ, Admissible x u ∧ (∀ j, u j = 4 ↔ ∃ k : ℕ, j = 2^k*s) ∧
        ∀ v : ℕ → ℝ, Admissible x v → v = u := by
  sorry

/-- Section 4, coverage at B = 3 without a bound on the number of changes. -/
theorem endpoint {x : ℝ} (hx : 0 < x) (hs : x ≤ 1/8) :
    ∃ u : ℕ → ℝ, Expansion x u ∧ ∀ n, u n = 0 ∨ u n = 1 ∨ u n = 3 := by
  sorry

/-- Section 4, a forced positive proportion for n = 3k and X = 4k. -/
theorem force_block {k : ℕ} (hk : 5 ≤ k) {u : ℕ → ℝ}
    (h : Expansion (gap (3*k)) u) (cap : ∀ i, u i ≤ 3) :
    k ≤ count u (4*k) := by
  sorry

/-- Theorem 2(i), explicit uniform count for the shifts 1 and min(B,4). -/
theorem logarithmic {B : ℝ} (hB : 3 < B) {K : ℕ} (hK : 2 ≤ (K : ℝ) * (min B 4 - 3))
    {x : ℝ} (hx : 0 < x) (hs : x ≤ 1/8) :
    ∃ u : ℕ → ℝ, Expansion x u ∧ (∀ n, u n = 0 ∨ u n = 1 ∨ u n = min B 4) ∧
      ∀ X, count u X ≤ K * (Nat.log 2 X + 1) := by
  sorry

/-- Theorem 2(i), necessary and sufficient condition for a uniform sublinear count. -/
theorem sparse_threshold {B : ℝ} (_hB : 1 ≤ B) : Uniform B ↔ 3 < B := by
  sorry

/-- Proposition 3, excluded rational targets below the doubling threshold. -/
theorem forbidden {B : ℝ} (hb : 1 ≤ B) (hl : B < 11/3) :
    ∀ᶠ n in atTop, ¬ ∃ u : ℕ → ℝ, Expansion (gap n) u ∧ (∀ j, u j ≤ B) ∧ Doubles u := by
  sorry

/-- Theorem 2(ii), least bound on the allowed shifts under doubling. -/
theorem doubling_threshold {B : ℝ} (hB : 1 ≤ B) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, 0 < x → x ≤ ε →
      ∃ u : ℕ → ℝ, Expansion x u ∧ (∀ j, u j ≤ B) ∧ Doubles u) ↔ 11/3 ≤ B := by
  sorry

end MersenneShifts
