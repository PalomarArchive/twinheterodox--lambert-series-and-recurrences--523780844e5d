module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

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

open Asymptotics

def correction (s : ℕ) : ℝ := value s ((4 : ℕ) : ℝ) - ordinary s

def restoredTerm (u : ℕ → ℝ) (n : ℕ) : ℝ := if u n = 0 then 0 else ordinary n

def changeSet (u : ℕ → ℝ) := {n : ℕ | 1 < u n}

/-- Proposition 12. Infinite changes with the relaxed spacing give an irrational correction. -/
theorem spaced_correction {a : ℕ → ℕ} (h : ∀ i, 3 ≤ a i)
    (sp : ∀ i, 2 * a i ≤ a (i+1) + 2) : Irrational (∑' i, correction (a i)) := by
  sorry

/-- Section 12. With infinitely many changes the spacing condition alone
implies irrationality of the restored sum. -/
theorem restore_spaced {x : ℚ} {u : ℕ → ℝ} (he : Expansion (x:ℝ) u)
    (hu : ∀ i, u i = 0 ∨ u i = 1 ∨ u i = 4) (hi : (changeSet u).Infinite)
    (sp : ∀ i j : ℕ, i < j → 1 < u i → 1 < u j → 2*i ≤ j+2) :
    ∃ y : ℝ, HasSum (restoredTerm u) y ∧ Irrational y := by
  sorry

/-- Corollary 13. No spacing condition is needed. -/
theorem restore_sparse {x : ℚ} {u : ℕ → ℝ} (he : Expansion (x:ℝ) u)
    (hu : ∀ i, u i = 0 ∨ u i = 1 ∨ u i = 4)
    (hs : (fun X => (count u X:ℝ)) =o[atTop] (fun X => Real.log X)) :
    ((changeSet u).Finite → ∃ y : ℚ, HasSum (restoredTerm u) (y:ℝ)) ∧
    ((changeSet u).Infinite → ∃ y : ℝ, HasSum (restoredTerm u) y ∧ Liouville y) := by
  sorry

/-- Every shift in the full forced interval exceeds two, even for real shifts. -/
theorem forced_interval {n : ℕ} (hn : 4 ≤ n) {u : ℕ → ℝ}
    (h : Expansion (gap n) u) (cap : ∀ i, u i ≤ 3) :
    (∀ j, n < j → j ≤ 3*n/2-1 → 2 < u j) ∧
    3*n/2-1-n ≤ count u (3*n/2-1) := by
  sorry

/-- A rational infinite ordinary subseries exists exactly when there is a small
rational target with a finite set of changes. -/
theorem rational_subseries_iff :
    (∃ (y : ℚ) (v : ℕ → ℝ), Expansion (y:ℝ) v ∧ ∀ i, v i = 0 ∨ v i = 1) ↔
    ∃ (x : ℚ) (u : ℕ → ℝ), 0 < x ∧ x ≤ 1/8 ∧ Expansion (x:ℝ) u ∧
      (∀ i, u i = 0 ∨ u i = 1 ∨ u i = 4) ∧ (changeSet u).Finite := by
  sorry

/-- Theorem 1(iii). One expansion per target, with spacing and an absolute
constant and cutoff in the bound on the number of changed denominators. -/
theorem sparse_changes :
    ∃ B N : ℕ, 0 < B ∧ ∀ x : ℝ, (0 < x ∧ x ≤ tail 3) ∨ x = 1/2 →
      ∃ u : ℕ → ℝ, Expansion x u ∧ (∀ i, u i = 0 ∨ u i = 1 ∨ u i = 4) ∧
      (∀ i j : ℕ, i < j → 1 < u i → 1 < u j → 2*i ≤ j+2) ∧
      ∀ X : ℕ, N ≤ X → (count u X:ℝ) ≤ B*(Real.log X / Real.log (Real.log X)) := by
  sorry

/-- The explicit count after Theorem 1(i). -/
theorem doubling_count {x : ℝ} {u : ℕ → ℝ} (he : Expansion x u) (hd : Doubles u) (X : ℕ) :
    count u X ≤ 1 + Nat.log 2 X := by
  sorry

/-- Theorem 1(iii)'s bound implies a sublogarithmic count. -/
theorem below_log {u : ℕ → ℝ} {N B : ℕ}
    (hc : ∀ X : ℕ, N ≤ X → (count u X:ℝ) ≤ B*(Real.log X / Real.log (Real.log X))) :
    (fun X => (count u X:ℝ)) =o[atTop] (fun X => Real.log X) := by
  sorry

/-- Section 12. Restoring the ordinary denominators in any sparse
expansion of one half gives a rational sum exactly when changes stop. -/
theorem restore_half {u : ℕ → ℝ} (he : Expansion (1/2) u)
    (hu : ∀ i, u i = 0 ∨ u i = 1 ∨ u i = 4) {N B : ℕ}
    (hc : ∀ X : ℕ, N ≤ X → (count u X:ℝ) ≤ B*(Real.log X / Real.log (Real.log X))) :
    (∃ y : ℚ, HasSum (restoredTerm u) (y:ℝ)) ↔ (changeSet u).Finite := by
  sorry

/-- The rational lower bound for the ordinary tail. -/
def lowerTail (n : ℕ) := z n + z n ^ 2 / 3

/-- Lemmas 4 and 5. Both comparison tables preserve the residual bounds.
After the last row the residual before each position through 2n exceeds the ordinary term. -/
theorem comparison_table {n : ℕ} {b r : ℝ} (hn : 4 ≤ n) (lo : 11/3 ≤ b) (hi : b ≤ 4)
    (U : ℕ → ℝ) (hU : U = tail ∨ U = lowerTail) (hr : 0 < r) (hr' : r ≤ U (n-1)) :
    (r ≤ U n → 0 < r ∧ r ≤ U n) ∧
    (ordinary n < r → 0 < r - ordinary n ∧ r - ordinary n ≤ U n) ∧
    (U n < r → r ≤ ordinary n →
      0 < r - value (n+1) b ∧ r - value (n+1) b ≤ U (n+1) ∧
      ∀ j : ℕ, n+1 < j → j ≤ 2*n →
        ordinary j < r - value (n+1) b - (tail (n+1) - tail (j-1))) := by
  sorry

/-- Lemma 6. The entire interval of possible continuations forces the same prefix. -/
theorem forced_prefix {s : ℕ} (hs : 5 ≤ s) {y : ℝ}
    (hl : 2*z (2*s) ≤ y) (hu : y ≤ ordinary (2*s-1)) :
    let x := value s 4 + tail s - tail (2*s-2) + y
    2*z s ≤ x ∧ x ≤ ordinary (s-1) ∧ ∀ u : ℕ → ℝ, Admissible x u →
      (∀ j, j < s → u j = 0) ∧ u s = 4 ∧ (∀ j, s < j → j ≤ 2*s-2 → u j = 1) ∧
      u (2*s-1) = 0 ∧ (∑' i, value (i+2*s) (u (i+2*s))) = y := by
  sorry

end MersenneShifts
