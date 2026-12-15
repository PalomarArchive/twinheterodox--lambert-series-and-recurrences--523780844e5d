module
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace CoprimeSums
open Real IntermediateField Finset
open scoped goldenRatio Classical

abbrev K := ℚ⟮(√5 : ℝ)⟯

def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n+2 => lucas (n+1) + lucas n

def kernel (z a b : ℝ) := (a*z+b*z^3)/(1-z^4)
def term (n : ℕ) (u v : ℝ) := u / n.fib + v / lucas n

def family (u v : ℕ → ℝ) : Prop :=
  (∀ n, u n ∈ K ∧ v n ∈ K) ∧ (Set.range fun n => (u n, v n)).Finite

def active (S : Set ℕ) (u v : ℕ → ℝ) := {n ∈ S | u n ≠ 0 ∨ v n ≠ 0}

def oddPart (S : Set ℕ) := {n ∈ S | Odd n}

def expanded (T : Set ℕ) (a b : ℕ → ℝ) (n : ℕ) :=
  if n ∈ T then kernel (φ⁻¹ ^ n) (a n) (b n) else 0

/-- The period-four input from Theorem 3 at the golden ratio, with only odd powers
in the numerator. It includes absolute convergence of the real series. -/
def periodicInput (T : Set ℕ) : Prop :=
  ∀ a b, family a b → Summable (expanded T a b) ∧
    ((∑' n, expanded T a b n) ∈ K ↔ (active T a b).Finite)

def weighted (S : Set ℕ) (u v : ℕ → ℝ) (n : ℕ) :=
  if n ∈ S then term n (u n) (v n) else 0

theorem lucas_formula (n : ℕ) : (lucas n : ℝ) = φ^n + ψ^n := by
  sorry

theorem binet {n : ℕ} (hn : Odd n) (u v : ℝ) :
    term n u v = kernel (φ⁻¹^n) (v+√5*u) (v-√5*u) := by
  sorry

theorem even_exception {S : Set ℕ} (hs : S.Pairwise Nat.Coprime) :
    {n ∈ S | Even n}.Subsingleton := by
  sorry

theorem weighted_criterion {S : Set ℕ} (hs : S.Pairwise Nat.Coprime)
    (h : periodicInput (oddPart S)) {u v : ℕ → ℝ} (hu : family u v) :
    Summable (weighted S u v) ∧
      ((∑' n, weighted S u v n) ∈ K ↔ (active S u v).Finite) := by
  sorry

theorem independence {S : Set ℕ} (hs : S.Pairwise Nat.Coprime) (hi : S.Infinite)
    (h : periodicInput (oddPart S)) (r u v : ℝ) (hr : r ∈ K) (hu : u ∈ K) (hv : v ∈ K)
    (eq : r + u*(∑' n : ℕ, if n ∈ S then (1:ℝ)/n.fib else 0) +
      v*(∑' n : ℕ, if n ∈ S then (1:ℝ)/lucas n else 0) = 0) :
    r = 0 ∧ u = 0 ∧ v = 0 := by
  sorry

theorem recover {F : Type} [Field F] (D : Finset ℕ) (hp : ∀ d ∈ D, 0 < d) (A : ℕ → ℕ → F)
    (diag : ∀ d ∈ D, A d d ≠ 0) (x y : ℕ → F)
    (rows : ∀ d ∈ D, (∑ e ∈ D with d ∣ e, A d e*x e) =
      ∑ e ∈ D with d ∣ e, A d e*y e) :
    ∀ d ∈ D, x d = y d := by
  sorry

theorem record_bound {F X Y : Type} [Field F] [Fintype X] [Fintype Y]
    (D : Finset ℕ) (hp : ∀ d ∈ D, 0 < d) (A : ℕ → ℕ → F)
    (diag : ∀ d ∈ D, A d d ≠ 0) (counts : X → ℕ → F)
    (sep : ∀ x y, (∀ d ∈ D, counts x d = counts y d) → x = y)
    (record : X → Y) (decode : Y → ℕ → F)
    (eq : ∀ x d, d ∈ D → decode (record x) d =
      ∑ e ∈ D with d ∣ e, A d e * counts x e) :
    Fintype.card X ≤ Fintype.card Y := by
  sorry

end CoprimeSums
