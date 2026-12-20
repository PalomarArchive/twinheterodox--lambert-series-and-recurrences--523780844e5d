module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace ReciprocalMass

/-- Coefficient at n after grouping the dilates with indices in S. -/
def grouped (A : ℕ → Prop) [DecidablePred A] (S : Finset ℕ) (c : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ S, if j ∣ n ∧ A (n/j) then c j else 0

def NewPrimes (A : ℕ → Prop) : Prop :=
  ∀ B : ℕ, ∃ d p : ℕ, A d ∧ p.Prime ∧ B < p ∧ p ∣ d

/-- The logarithmic blocks with *all* primes and their doubles allowed. -/
def Blocks (d : ℕ) : Prop :=
  (∃ k : ℕ, 3 ≤ k ∧ k ∣ d ∧ (k:ℝ) ≤ Real.log d ∧ Real.log d < (k:ℝ)+1) ∨
    d.Prime ∨ ∃ p : ℕ, p.Prime ∧ d = 2*p

/-- A prime beyond every multiplier isolates a coefficient arbitrarily far out. -/
theorem fresh (A : ℕ → Prop) [DecidablePred A] (h0 : ¬ A 0) (hA : NewPrimes A)
    (S : Finset ℕ) (hs : S.Nonempty) (c : ℕ → ℚ)
    (hc : ∀ j ∈ S, 0 < j ∧ c j ≠ 0) (N : ℕ) :
    ∃ n > N, grouped A S c n ≠ 0 := by
  sorry

/-- No infinite subset of the blocks, even enlarged by primes and their doubles,
admits eventual cancellation after a nontrivial finite rational dilation. -/
theorem blocks (A : ℕ → Prop) [DecidablePred A] (h0 : ¬ A 0)
    (hun : ∀ M : ℕ, ∃ d > M, A d) (ha : ∀ d, A d → Blocks d)
    (S : Finset ℕ) (hs : S.Nonempty) (c : ℕ → ℚ)
    (hc : ∀ j ∈ S, 0 < j ∧ c j ≠ 0) (N : ℕ) :
    ∃ n > N, grouped A S c n ≠ 0 := by
  sorry

open Finset Real Filter
open scoped Classical Topology

def through (A : ℕ → Prop) (x : ℝ) := (Icc 1 ⌊x⌋₊).filter A

def mass (A : ℕ → Prop) (x : ℝ) := ∑ d ∈ through A x, (1:ℝ) / d

def logBlocks (d : ℕ) : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ k ∣ d ∧ (k:ℝ) ≤ log d ∧ log d < (k:ℝ)+1

def value (b : ℕ) (a : ℕ → ℤ) : ℝ :=
  ∑' d : ℕ, (a d : ℝ) / ((b : ℝ)^d - 1)

def lambert (b : ℕ) (A : ℕ → Prop) : ℝ :=
  ∑' d : ℕ, if A d then 1 / ((b : ℝ)^d - 1) else 0

def combination (b : ℕ) (A : ℕ → Prop) (S : Finset ℕ) (c : ℕ → ℚ) : ℝ :=
  ∑ j ∈ S, (c j : ℝ) * lambert (b^j) A

def Bounded (a : ℕ → ℤ) : Prop := ∃ H : ℕ, ∀ d, |a d| ≤ H

def support (a : ℕ → ℤ) (d : ℕ) := a d ≠ 0

def Unbounded (A : ℕ → Prop) : Prop := ∀ N : ℕ, ∃ d > N, A d

def T (x : ℝ) := log (log x)

def Thin (A : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ x : ℝ in atTop, mass A x * log (T x) / T x < ε

def Lower (A : ℕ → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℝ in atTop, δ * T x / log (T x) ≤ mass A x

def eligible (Z H : ℝ) (d : ℕ) : Prop :=
  ∃ h v : ℕ, d = h*v ∧ 0 < h ∧ (h:ℝ) ≤ H ∧ 1 < v ∧
    ∀ p : ℕ, p.Prime → p ∣ v → Z < p

def cutoff (x : ℝ) := (log x)^2

def restricted (A : ℕ → Prop) (C x : ℝ) : ℝ :=
  mass (fun d => A d ∧ eligible (cutoff x) (C * log (T x)^3) d) x

def LocalLower (A : ℕ → Prop) : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ x : ℝ in atTop,
    δ * T x / log (T x) ≤ restricted A C x

def Polynomial (A : ℕ → Prop) : Prop :=
  ∃ k : ℕ, ∀ᶠ x in atTop, mass A x ≤ T x ^ k

theorem lower {b : ℕ} (hb : 2 ≤ b) (a : ℕ → ℤ) (ha : Bounded a)
    (hu : Unbounded (support a)) (hq : ∃ q : ℚ, value b a = q) :
    Lower (support a) := by
  sorry

theorem restricted_mass {b : ℕ} (hb : 2 ≤ b) (a : ℕ → ℤ) (ha : Bounded a)
    (hu : Unbounded (support a)) (hq : ∃ q : ℚ, value b a = q)
    (hp : Polynomial (support a)) :
    LocalLower (support a) ∧ Tendsto cutoff atTop atTop ∧
      ∀ C : ℝ, ∀ᶠ x : ℝ in atTop, C * log (T x)^3 < cutoff x := by
  sorry

theorem dilation {b : ℕ} (hb : 2 ≤ b) (A : ℕ → Prop) [DecidablePred A]
    (hA : Thin A) (S : Finset ℕ) (hp : ∀ j ∈ S, 0 < j) (c : ℕ → ℚ) :
    (∃ q : ℚ, combination b A S c = q) ↔
      ∀ᶠ n : ℕ in atTop, grouped A S c n = 0 := by
  sorry

theorem fresh_independent {b : ℕ} (hb : 2 ≤ b) (A : ℕ → Prop) (h0 : ¬ A 0)
    (hA : Thin A) (hp : NewPrimes A) (S : Finset ℕ) (hs : S.Nonempty)
    (c : ℕ → ℚ) (hc : ∀ j ∈ S, 0 < j ∧ c j ≠ 0) :
    Irrational (combination b A S c) := by
  sorry

theorem composite (d : ℕ) (h : logBlocks d) : 1 < d ∧ ¬ d.Prime := by
  sorry

theorem block_count :
    Tendsto (fun x : ℝ => (#(through logBlocks x):ℝ) / (x / log x)) atTop (𝓝 1) := by
  sorry

theorem block_mass : ∀ᶠ x : ℝ in atTop, |mass logBlocks x - log (log x)| ≤ 10 := by
  sorry

theorem block_independent {b : ℕ} (hb : 2 ≤ b) (A : ℕ → Prop)
    (hun : Unbounded A) (ha : ∀ d, A d → logBlocks d)
    (S : Finset ℕ) (hs : S.Nonempty) (c : ℕ → ℚ)
    (hc : ∀ j ∈ S, 0 < j ∧ c j ≠ 0) : Irrational (combination b A S c) := by
  sorry

end ReciprocalMass
