module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors

@[expose] public section
namespace LambertVariation
open Finset

/-- An input T lists the coordinates set to one. M lists the distinct monomial supports. -/
def bit (M : Finset (Finset ℕ)) (T : Finset ℕ) : ℤ :=
  if Even (M.filter (· ⊆ T)).card then 0 else 1

def weight (M : Finset (Finset ℕ)) (E : Finset ℕ) : ℤ :=
  ∑ T ∈ E.powerset, bit M T

/-- The free coordinates are U and the fixed ones are B. -/
def face (M : Finset (Finset ℕ)) (U B : Finset ℕ) : ℤ :=
  ∑ T ∈ U.powerset, bit M (T ∪ B)

/-- A support-sensitive cover, with the joint bound on size and missed coordinates. -/
theorem covering (E : Finset ℕ) (M : Finset (Finset ℕ)) (hm : M ⊆ E.powerset)
    (j : ℕ) (hw : ¬ (2:ℤ)^j ∣ weight M E) :
    ∃ F ⊆ M, F.Nonempty ∧ F.card + (E \ F.biUnion id).card ≤ j := by
  sorry

/-- A cube of at least jk coordinates and weight nonzero modulo 2^j has an odd k-face. -/
theorem odd_face (E : Finset ℕ) (M : Finset (Finset ℕ)) (hm : M ⊆ E.powerset)
    (j k : ℕ) (hk : 0 < k) (hsize : j*k ≤ E.card) (hw : ¬ (2:ℤ)^j ∣ weight M E) :
    ∃ U B : Finset ℕ, U ∪ B ⊆ E ∧ Disjoint U B ∧ U.card = k ∧ ¬ (2:ℤ) ∣ face M U B := by
  sorry

noncomputable section
open Filter
open scoped Classical BigOperators

def value (b : ℕ) (a : ℕ → ℤ) : ℝ :=
  ∑' d : ℕ, (a d : ℝ) / ((b : ℝ)^d - 1)

def mark (P : Prop) : ℝ := if P then 1 else 0

namespace Mesh
abbrev Test (I : Type) := (I → ℕ) → ℝ

variable {I : Type} [Fintype I] {R K L : ℕ} {f g : Test I}

def point {I : Type} {R : ℕ} (x : I → Fin R) : I → ℕ := fun i => x i

def mean (R : ℕ) (f : Test I) := 𝔼 x : I → Fin R, f (point x)

abbrev Vertex (k : ℕ) := Fin k × Bool
abbrev Copy (k : ℕ) := Fin k × (Fin k → Bool)

def copies (k : ℕ) : Finset (Copy k) := univ.filter fun a => a.2 a.1 = false
def count (k : ℕ) := (copies k).card

variable {k R : ℕ}

def lift (v : Fin k → Test (Fin k)) (a : Copy k) : Test (Vertex k) :=
  fun x => v a.1 (fun i => x (i,a.2 i))

def Ignores {α : Type} (v : Fin k → (Fin k → ℕ) → α) :=
  ∀ j x y, (∀ i, i ≠ j → x i = y i) → v j x = v j y

def Uniform (v : Fin k → Test (Fin k)) (R : ℕ) (η : ℝ) :=
  ∀ s ⊆ copies k, |mean R (∏ a ∈ s, lift v a)-1| ≤ η

/-- Finitary specialization of Conlon, Fox and Zhao, A relative Szemerédi theorem,
Definition 2.8 and Theorem 2.12. Edge j omits coordinate j. Both copies of the
omitted coordinate give the same edge, so we enumerate just the one marked false. -/
def Removal : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε →
  ∃ η : ℝ, 0 < η ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → 0 < R →
    ∀ g v : Fin k → Test (Fin k), Ignores g → Ignores v →
      (∀ j x, 0 ≤ g j x ∧ g j x ≤ v j x) → Uniform v R η →
      mean R (∏ j, g j) ≤ η →
      ∃ d : Fin k → (Fin k → ℕ) → Prop, Ignores d ∧
        (∀ x : Fin k → Fin R, ∃ j, d j (point x)) ∧
        ∀ j, mean R (fun x => g j x * mark (d j x)) ≤ ε

end Mesh

namespace Walk
def effect (f : ℕ → ℤ) (q n : ℕ) : ℤ :=
  if q=1 then f n else f (q*n)-f n

end Walk

open Walk

/-- For q=1 the changes are those of f itself. Otherwise compare the differences
    f(qn)-f(n) at n and n+h. All arguments must lie in [1,X]. -/
def moves (f : ℕ → ℤ) (q h : ℕ) (X : ℝ) :=
  (Icc 1 ⌊X⌋₊).filter fun n => (↑(q*(n+h)):ℝ) ≤ X ∧ effect f q (n+h) ≠ effect f q n

def altered (f : ℕ → ℤ) (p : ℕ) (X : ℝ) :=
  (Icc 1 ⌊X⌋₊).filter fun n => (↑(p*n):ℝ) ≤ X ∧ f (p*n) ≠ f n

def regular (f : ℕ → ℤ) (q : ℕ) (X u : ℝ) :=
  ∀ h : ℕ, 0 < h → (h:ℝ) ≤ u → u ≤ ((moves f q h X).card:ℝ)

def variationAt (f : ℕ → ℤ) (B : ℕ) (X u : ℝ) :=
  regular f 1 X u ∧ ∃ E : Finset ℕ, E.card ≤ B ∧
    ∀ p : ℕ, p.Prime → (p:ℝ) ≤ u → p ∉ E →
      u ≤ ((altered f p X).card:ℝ) ∧ regular f p X u

namespace Cube
def successful (f : ℕ → ℤ) (Q : ℕ) (Y : ℝ) :=
  (Icc 1 ⌊Y⌋₊).filter (fun n => n*Q ≤ ⌊Y⌋₊ ∧
    ¬(2:ℤ) ∣ ∑ d ∈ Q.divisors.filter (fun d => d.Coprime (Q/d)), f (n*d))

end Cube

/-- The three variation bounds in the abstract share one exponent. The two
    multiplicative assertions have the same exceptional set at each X. -/
theorem variation (hr : Mesh.Removal) (b : ℕ) (hb : 2 ≤ b) (f : ℕ → ℤ)
    (C : ℕ) (hf : ∀ d, |f d| ≤ C) (hn : ∀ d, 0 ≤ f d)
    (hi : {d | f d ≠ 0}.Infinite) (hq : ∃ q : ℚ, value b f = q) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℕ, ∀ᶠ X : ℝ in atTop, variationAt f B X (X^δ) := by

  sorry

/-- Each color gets a single sequence of cutoffs valid for all fixed
    monochromatic Q, including nonsquarefree Q. -/
theorem prime_coloring (f : ℕ → ℤ) (hf : ∀ d, f d = 0 ∨ f d = 1)
    (hi : {d | f d ≠ 0}.Infinite) (hq : ∃ q : ℚ, value 2 f = q) :
    ∃ K L : ℕ, ∃ g : ℕ → ℕ, (∀ p, g p ≤ K) ∧
      ∀ k ≤ K, ∃ Y : ℕ → ℝ, Tendsto Y atTop atTop ∧
      ∀ Q : ℕ, 1 < Q → (∀ p ∈ Q.primeFactors, L < p ∧ g p = k) → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in atTop, Y i ^ (1-ε) ≤ ((Cube.successful f Q (Y i)).card:ℝ) := by

  sorry

end
end LambertVariation
