module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace PowerClasses
open Polynomial

/-- Index zero contributes zero regardless of the value of A there. -/
def L (b : ℝ) (A : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if A n then 1 / (b^n - 1) else 0

/-- The common support in one period, for those odd parts with at least one selected level. -/
def Pattern (A : ℕ → Bool) (r : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.range r ∧ 0 ∈ S ∧
  (∀ n : ℕ, 0 < n → A (2^r*n) = A n) ∧
  ∀ t : ℕ, Odd t → ∀ i < r, (A (2^i*t) = true ↔ A t = true ∧ i ∈ S)

/-- With no selected odd exponent the two signs give equal sums. -/
theorem odd_free (b : ℝ) (A : ℕ → Bool) (h : ∀ n : ℕ, Odd n → A n = false) :
    L (-b) A = L b A := by
  sorry

/-- The common polynomial yields a rational relation with coefficient one at the negative base. -/
theorem relation (b : ℝ) (hb : 2 ≤ b) (A : ℕ → Bool) (r : ℕ) (hr : 0 < r)
    (S : Finset ℕ) (h : Pattern A r S) (Q : ℚ[X]) (hq : (∑ i ∈ S, (X:ℚ[X])^i)*Q = 1-X^r) :
    L (-b) A - L b A + 2 * ∑ i ∈ Q.support, (Q.coeff i:ℝ) *
      (L (b^(2^i:ℕ)) A - L ((b^2)^(2^i:ℕ)) A) = 0 := by
  sorry

open Filter Finset Real DirichletCharacter
open scoped Classical

abbrev DC := DirichletCharacter ℂ

structure Tone where
  level : ℕ
  pos : 0 < level
  χ : DC level
  prim : χ.IsPrimitive

namespace Tone
def atNat (x : Tone) (n : ℕ) := x.χ n

end Tone

def LargeSieve (C : ℝ) : Prop :=
  ∀ N F : ℕ, 0 < N → 0 < F → ∀ I : Finset Tone, (∀ x ∈ I, x.level ≤ F) →
    ∀ a : ℕ → ℂ, ∑ x ∈ I, ‖∑ n ∈ Icc 1 N, a n * x.atNat n‖^2 ≤
      C * (N + (F:ℝ)^2) * ∑ n ∈ Icc 1 N, ‖a n‖^2

def value (b : ℕ) (a : ℕ → ℤ) : ℝ :=
  ∑' d : ℕ, (a d : ℝ) / ((b : ℝ)^d - 1)

def window (Z : ℝ) : Finset ℕ :=
  (range (⌊2 * Z⌋₊ + 1)).filter fun p => p.Prime ∧ Z ≤ p

def changes (a : ℕ → ℤ) (r p : ℕ) (Y : ℝ) : Finset ℕ :=
  (Icc 1 ⌊Y⌋₊).filter fun n => a (p^r*n) ≠ a n

def few (a : ℕ → ℤ) (r : ℕ) (Z Y u : ℝ) :=
  (window Z).filter fun p => ((changes a r p Y).card : ℝ) ≤ u

def PolynomialSearch (a : ℕ → ℤ) (r : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ᶠ Z : ℝ in atTop, ((few a r Z (Z ^ C) (Z ^ δ)).card : ℝ) < ε * Z / log Z

def Bounded (a : ℕ → ℤ) := ∃ M : ℕ, ∀ n, |a n| ≤ M

def RationalValue (b : ℕ) (a : ℕ → ℤ) := ∃ q : ℚ, value b a = q

def searchFor (b r : ℕ) :=
  ∀ a : ℕ → ℤ, Bounded a → {n | a n ≠ 0}.Infinite → RationalValue b a →
    PolynomialSearch a r

def hits (P : ℕ → Prop) (X : ℝ) : Finset ℕ :=
  (Icc 1 ⌊X⌋₊).filter P

def Sparse (P : ℕ → Prop) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ᶠ X : ℝ in atTop, ((hits P X).card:ℝ) ≤ X^α

def Classes (A : ℕ → Bool) (r : ℕ) : Prop :=
  (∃ n : ℕ, 0 < n ∧ A n = true) ∧
  ∀ k n : ℕ, 0 < k → 0 < n → A (k^r*n) = A n

def Colors (b r : ℕ) : Prop :=
  ∀ (s : Finset ℕ) (A B : ℕ → ℕ → Bool),
    (∀ i ∈ s, Classes (A i) r) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ n, 0 < n → A i n = true → A j n = false) →
    (∀ i ∈ s, Sparse fun n => B i n ≠ A i n) →
    ∀ c : ℕ → ℤ, (∃ q : ℚ, (∑ i ∈ s, (c i:ℝ)*L b (B i)) = q) →
      ∀ i ∈ s, c i = 0

def plus (b : ℕ) (A : ℕ → Bool) (j : ℕ) := L ((b:ℝ)^j) A

def minus (b : ℕ) (A : ℕ → Bool) (j : ℕ) := L ((-(b:ℝ))^j) A

def dot (s : Finset ℕ) (c : ℕ → ℤ) (v : ℕ → ℝ) := ∑ i ∈ s, (c i : ℝ)*v i

def Relates (b : ℕ) (A : ℕ → Bool) (s t : Finset ℕ) (c d : ℕ → ℤ) :=
  ∃ q : ℚ, dot s c (plus b A) + dot t d (minus b A) = q

def Positive (b : ℕ) (A : ℕ → Bool) :=
  ∀ (s : Finset ℕ) (c : ℕ → ℤ), (∀ i ∈ s, 0 < i) →
    (∃ q : ℚ, dot s c (plus b A) = q) → ∀ i ∈ s, c i = 0

def Joint (b : ℕ) (A : ℕ → Bool) :=
  ∀ (s t : Finset ℕ) (c d : ℕ → ℤ), (∀ i ∈ s, 0 < i) → (∀ i ∈ t, Odd i) →
    Relates b A s t c d → (∀ i ∈ s, c i = 0) ∧ ∀ i ∈ t, d i = 0

def Exceptional (A : ℕ → Bool) (r : ℕ) :=
  (∀ n : ℕ, Odd n → A n = false) ∨
    ∃ S : Finset ℕ, Pattern A r S ∧ (∑ i ∈ S, (X:ℚ[X])^i) ∣ 1-X^r

def Restricted (A B : ℕ → Bool) (S : Finset ℕ) : Prop :=
  ∀ t : ℕ, Odd t → t ∉ S → ∀ i : ℕ, B (2^i*t) = A (2^i*t)

def Changing (B : ℕ → Bool) (r : ℕ) := {n : ℕ | B (2^r*n) ≠ B n}.Infinite

def powers (r n : ℕ) : Bool := decide (∃ k : ℕ, n = k^r)

def OffRay (B : ℕ → Bool) :=
  ∀ n : ℕ, 0 < n → (∀ i : ℕ, n ≠ 2^i) → B n = true

def Repeats (B : ℕ → Bool) :=
  {i : ℕ | B (2^i) = false}.Infinite ∧ {i : ℕ | B (2^i) = true}.Infinite

/-- The polynomial search, with arbitrary exceptional proportion. -/
theorem polynomial_search {C : ℝ} (H : LargeSieve C) (hc : 1 ≤ C) {b r : ℕ}
    (hb : 2 ≤ b) (hr : 0 < r) : searchFor b r := by
  sorry

/-- The power saving of the abstract, with a longer cutoff than in Theorem 3(ii). -/
theorem long_search {C : ℝ} (H : LargeSieve C) (hc : 1 ≤ C) {b r : ℕ}
    (hb : 2 ≤ b) (hr : 0 < r) {a : ℕ → ℤ} (ha : Bounded a)
    (hu : {n | a n ≠ 0}.Infinite) (hv : RationalValue b a) :
    let c := (1:ℝ)/(10000000*(↑(r*b:ℕ):ℝ))
    ∀ᶠ Z : ℝ in atTop,
      ((few a r Z (Z^(Z^(5*c))) (Z^c)).card:ℝ) < Z^(1-c) := by
  sorry

/-- Independence for disjoint nonempty colors after subpower edits. -/
theorem color_independence {C : ℝ} (H : LargeSieve C) (hc : 1 ≤ C) {b r : ℕ}
    (hb : 2 ≤ b) (hr : 0 < r) : Colors b r := by
  sorry

/-- Positive powers and preservation of independence for both signs. -/
theorem edit_independence {C : ℝ} (H : LargeSieve C) (hc : 1 ≤ C) {b r : ℕ}
    (hb : 2 ≤ b) (hr : 0 < r) {A B : ℕ → Bool} (ha : Classes A r)
    (he : Sparse fun n => B n ≠ A n) : Positive b B ∧ (Joint b A → Joint b B) := by
  sorry

/-- Exact dependence criterion for unions of whole classes. -/
theorem sign_criterion {C : ℝ} (H : LargeSieve C) (hc : 1 ≤ C) {b r : ℕ}
    (hb : 2 ≤ b) (hr : 0 < r) {A : ℕ → Bool} (ha : Classes A r) :
    ¬Joint b A ↔ Exceptional A r := by
  sorry

/-- Changing the perfect powers on a finite set of odd parts. -/
theorem edited_powers {C : ℝ} (H : LargeSieve C) (hc : 1 ≤ C) {b r : ℕ}
    (hb : 2 ≤ b) (hr : 0 < r) {B : ℕ → Bool} {S : Finset ℕ}
    (he : Restricted (powers r) B S) : Joint b B ↔ Changing B r := by
  sorry

/-- Deletions among the powers of two. -/
theorem ray_deletion {C : ℝ} (H : LargeSieve C) (hc : 1 ≤ C) {b : ℕ}
    (hb : 2 ≤ b) {B : ℕ → Bool} (he : OffRay B) : Joint b B ↔ Repeats B := by
  sorry

end PowerClasses
