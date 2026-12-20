module

public import LambertVariation.Exceptions

@[expose] public section
noncomputable section
namespace LambertVariation
open Finset Filter
open scoped Classical

/-- The three variation bounds in the abstract share one exponent. The two
    multiplicative assertions have the same exceptional set at each X. -/
theorem variation (hr : Mesh.Removal) (b : ℕ) (hb : 2 ≤ b) (f : ℕ → ℤ)
    (C : ℕ) (hf : ∀ d, |f d| ≤ C) (hn : ∀ d, 0 ≤ f d)
    (hi : {d | f d ≠ 0}.Infinite) (hq : ∃ q : ℚ, value b f = q) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℕ, ∀ᶠ X : ℝ in atTop, variationAt f B X (X^δ) := by
  exact Ladder.many (Sequence.of_rat hb hf hn hi hq).some hr

/-- Each color gets a single sequence of cutoffs valid for all fixed
    monochromatic Q, including nonsquarefree Q. -/
theorem prime_coloring (f : ℕ → ℤ) (hf : ∀ d, f d = 0 ∨ f d = 1)
    (hi : {d | f d ≠ 0}.Infinite) (hq : ∃ q : ℚ, value 2 f = q) :
    ∃ K L : ℕ, ∃ g : ℕ → ℕ, (∀ p, g p ≤ K) ∧
      ∀ k ≤ K, ∃ Y : ℕ → ℝ, Tendsto Y atTop atTop ∧
      ∀ Q : ℕ, 1 < Q → (∀ p ∈ Q.primeFactors, L < p ∧ g p = k) → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in atTop, Y i ^ (1-ε) ≤ ((Cube.successful f Q (Y i)).card:ℝ) := by
  have h1 (d) : |f d| ≤ ((1:ℕ):ℤ) := by rcases hf d with he|he <;> simp [he]
  have h2 (d) : 0 ≤ f d := by specialize hf d;omega
  exact Cube.coloring (Sequence.of_rat (by decide) h1 h2 hi hq).some hf

end LambertVariation
