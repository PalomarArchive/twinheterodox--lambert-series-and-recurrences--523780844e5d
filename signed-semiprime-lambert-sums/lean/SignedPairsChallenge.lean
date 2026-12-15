module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset
open scoped Classical

def penalty {d : ℕ} (good x : Fin d → Bool) : ℕ :=
  ∏ i, if x i = good i then 1 else 2

def shift (b : Bool) : ℝ := if b then 1/2 else 0

def admissible (n : ℕ) := n.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p*q

def channel (b : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℝ := (a n : ℝ) / ((b:ℝ)^n-1)

def bit (E : Set ℕ) (n : ℕ) : ℤ := if n ∈ E then 1 else 0

def series (b : ℕ) (E : Set ℕ) := ∑' n, channel b (bit E) n

/-- The bounded integer criterion in Theorem 1, including convergence. -/
def criterion (b : ℕ) : Prop := ∀ a : ℕ → ℤ,
  (∀ n, a n ≠ 0 → admissible n) → (∃ C : ℕ, ∀ n, (a n).natAbs ≤ C) →
  Summable (channel b a) ∧
  ((∃ q : ℚ, (q:ℝ) = ∑' n, channel b a n) ↔ (Function.support a).Finite)

theorem mass {d : ℕ} (good : Fin d → Bool) :
    (∑ x, penalty good x) = 3^d := by
  sorry

theorem common_bits {ι : Type} [Fintype ι] {d t : ℕ} (good : ι → Fin d → Bool)
    (small : Fintype.card ι * 3^d < 2^d * 2^(d-t)) :
    ∃ x : Fin d → Bool, ∀ a, t ≤ #{i | x i = good a i} := by
  sorry

theorem half_separation (a : ℝ) :
    ∃ b : Bool, ∀ z : ℤ, 1/4 ≤ |a + shift b - z| := by
  sorry

theorem universal_shift {ι : Type} [Fintype ι] {d t : ℕ} (A : ι → Fin d → ℝ)
    (small : Fintype.card ι * 3^d < 2^d * 2^(d-t)) :
    ∃ x : Fin d → Bool, ∀ a, ∀ z : Fin d → ℤ,
      (t:ℝ)/4 ≤ ∑ i, |A a i + shift (x i) - z i| := by
  sorry

theorem difference {b : ℕ} (hb : criterion b) (E F : Set ℕ)
    (he : ∀ i ∈ E, admissible i) (hf : ∀ i ∈ F, admissible i) :
    (∃ q : ℚ, (q:ℝ) = series b E - series b F) ↔ ((E \ F) ∪ (F \ E)).Finite := by
  sorry

theorem independent {b : ℕ} (hb : criterion b) {ι : Type} [Fintype ι]
    (E : ι → Set ℕ) (he : ∀ i n, n ∈ E i → admissible n)
    (hi : ∀ i, (E i).Infinite) (hd : ∀ i j, i ≠ j → (E i ∩ E j).Finite)
    (c : ι → ℤ) (r : ℚ) (eq : (r:ℝ) = ∑ i, (c i : ℝ) * series b (E i)) :
    ∀ i, c i = 0 := by
  sorry

end SignedPairs
