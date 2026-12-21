module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Data.Int.ModEq

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Squarefree

public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PowerClasses

/-- Index zero contributes zero regardless of the value of A there. -/
def L (b : ℝ) (A : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if A n then 1 / (b^n - 1) else 0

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

def window (Z : ℝ) : Finset ℕ :=
  (range (⌊2 * Z⌋₊ + 1)).filter fun p => p.Prime ∧ Z ≤ p

def hits (P : ℕ → Prop) (X : ℝ) : Finset ℕ :=
  (Icc 1 ⌊X⌋₊).filter P

def Sparse (P : ℕ → Prop) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ᶠ X : ℝ in atTop, ((hits P X).card:ℝ) ≤ X^α

end PowerClasses

namespace FormPrimes

structure Form where
  a : ℤ
  c : ℤ
  d : ℤ

def disc (Q : Form) := Q.c^2 - 4 * Q.a * Q.d

def value (Q : Form) (x y : ℤ) := Q.a * x^2 + Q.c * x * y + Q.d * y^2

/-- Modulus one removes the residue restriction. Primitivity means that every
common divisor of the two coordinates is a unit in the integers. -/
def represents (Q : Form) (prim : Bool) (m r s n : ℤ) : Prop :=
  ∃ x y : ℤ, value Q x y = n ∧ x ≡ r [ZMOD m] ∧ y ≡ s [ZMOD m] ∧
    (prim = true → IsRelPrime x y)

theorem prime_invariance (Q : Form) (p u v m r s n : ℤ) (prim : Bool)
    (hp : Prime p) (hd : ¬p ∣ 2 * disc Q) (h : p = u^2 - disc Q * v^2)
    (hu : u ≡ 1 [ZMOD m]) (hv : v ≡ 0 [ZMOD m]) :
    represents Q prim m r s n ↔ represents Q prim m r s (p*n) := by
  sorry

open Filter Finset PowerClasses Real Topology
open scoped Classical

variable {F : Filter ℕ} {ι : Type} {α : Type}

def combination (b : ℕ) (s : Finset ι) (j : ι → ℕ) (c : ι → ℚ) (A : ι → ℕ → Bool) : ℝ :=
  ∑ i ∈ s, (c i:ℝ) * L ((b:ℝ)^j i) (A i)

def weight (s : Finset ι) (j : ι → ℕ) (c : ι → ℚ) (A : ι → ℕ → Bool) (n : ℕ) : ℚ :=
  ∑ i ∈ s, if j i ∣ n ∧ A i (n / j i) then c i else 0

def RatVal (y : ℝ) := ∃ q : ℚ, y = q

def Frequent (P : ℕ → Prop) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ Z : ℝ in atTop, ρ * Z / log Z ≤ (((window Z).filter P).card : ℝ)

def ChebSplit (F : Filter ℕ) : Prop :=
  F ≤ atTop ∧ (∀ᶠ p : ℕ in F, Nat.Prime p) ∧ (∀ P : ℕ → Prop, (∀ᶠ p : ℕ in F, P p) → Frequent P)

def Cyclotomic (F : Filter ℕ) : Prop :=
  ∀ m : ℤ, m ≠ 0 → ∀ᶠ p : ℕ in F, (p:ℤ) ≡ 1 [ZMOD m]

def NarrowRay (F : Filter ℕ) : Prop :=
  ∀ d M : ℤ, (¬ ∃ s : ℤ, d = s^2) → M ≠ 0 → ∀ᶠ p : ℕ in F,
    ∃ (x y : ℚ) (t w : ℤ), 2*x = t ∧ x^2-d*y^2 = w ∧
      (1+M*x)^2-d*(M*y)^2 = (p:ℚ)

abbrev Test := Form × Bool × ℕ × ℤ × ℤ

def answers (w : Test) (n : ℕ) :=
  represents w.1 w.2.1 (w.2.2.1+1) w.2.2.2.1 w.2.2.2.2 n

def Selected (A : ℕ → Bool) :=
  ∃ (m : ℕ) (s : Finset Test), 0 < m ∧
    ∀ n k : ℕ, 0 < n → 0 < k → n ≡ k [MOD m] →
      (∀ w ∈ s, answers w n ↔ answers w k) → A n = A k

def Independent (b : ℕ) (P : α → Prop) (D : α → ℕ → Bool) :=
  ∀ (s : Finset (α × ℕ)) (c : α × ℕ → ℚ) (B : α × ℕ → ℕ → Bool),
    (∀ i ∈ s, P i.1) → (∀ i ∈ s, 0 < i.2) →
    (∀ i ∈ s, Sparse fun n => B i n ≠ D i.1 n) →
    RatVal (combination b s Prod.snd c B) → ∀ i ∈ s, c i = 0

def represented (k n : ℕ) : Bool :=
  decide (∃ x y : ℤ, x^2 + (k:ℤ)*y^2 = n)

def proportion (E : ℕ → Prop) (N : ℕ) : ℝ :=
  (((Nat.primesLE N).filter E).card:ℝ) / N.primeCounting

def PositiveDensity (E : ℕ → Prop) :=
  ∃ ρ : ℝ, 0 < ρ ∧ Tendsto (proportion E) atTop (𝓝 ρ)

def pattern (Q T : Finset ℕ) (n : ℕ) : Bool :=
  decide (∀ q ∈ Q, represented q n = true ↔ q ∈ T)

def Odds (Q : Finset ℕ) := ∀ q ∈ Q, Nat.Prime q ∧ 2 < q

variable {G : Type} [Group G] [Fintype G] {Q : Finset ℕ}
  {U I : ℕ → Subgroup G} {fr : ℕ → G}

def ChebClasses (fr : ℕ → G) :=
  ∀ D : G → Prop, (∀ x y, D x → D (y*x*y⁻¹)) →
    Tendsto (proportion (fun p => D (fr p))) atTop
      (𝓝 (((univ.filter D).card:ℝ) / Fintype.card G))

def Ramification (Q : Finset ℕ) (U I : ℕ → Subgroup G) : Prop :=
  ∀ q ∈ Q, (U q).Normal ∧ ¬ I q ≤ U q ∧
    ∀ l : ℕ, Nat.Prime l → ¬ l ∣ 4*q → I l ≤ U q

def Cox (Q : Finset ℕ) (U : ℕ → Subgroup G) (fr : ℕ → G) :=
  ∀ q ∈ Q, ∀ᶠ p : ℕ in atTop, p.Prime → (represented q p = true ↔ fr p ∈ U q)

section
variable {s : Finset ι} {j : ι → ℕ}
  {A B : ι → ℕ → Bool} {b : ℕ} {C : ℝ}

theorem cancellation (H : LargeSieve C) (hC : 1 ≤ C) (h : ChebSplit F)
    (hc : Cyclotomic F) (hr : NarrowRay F) (hb : 2 ≤ b) (hj : ∀ i ∈ s, 0 < j i)
    (ha : ∀ i ∈ s, Selected (A i)) (c : ι → ℚ) :
    (RatVal (combination b s j c A) ↔ ∀ n : ℕ, 0 < n → weight s j c A n = 0) ∧
    (RatVal (combination b s j c A) → combination b s j c A = 0) := by
  sorry

theorem edited (H : LargeSieve C) (hC : 1 ≤ C) (h : ChebSplit F)
    (hc : Cyclotomic F) (hr : NarrowRay F) (hb : 2 ≤ b) (hj : ∀ i ∈ s, 0 < j i)
    (ha : ∀ i ∈ s, Selected (A i)) (he : ∀ i ∈ s, Sparse fun n => B i n ≠ A i n)
    (c : ι → ℚ) :
    RatVal (combination b s j c B) ↔ ∀ᶠ n in atTop, weight s j c B n = 0 := by
  sorry

end

theorem pattern_density (ho : Odds Q) (hr : Ramification Q U I)
    (hc : ChebClasses fr) (hx : Cox Q U fr) (T : Finset ℕ) :
    PositiveDensity (fun p => pattern Q T p = true) := by
  sorry

theorem pattern_independence {F : Filter ℕ} {b : ℕ} {C : ℝ} (H : LargeSieve C)
    (hC : 1 ≤ C) (h : ChebSplit F) (hc : Cyclotomic F) (hr : NarrowRay F) (hb : 2 ≤ b)
    (ho : Odds Q) (hi : Ramification Q U I) (hch : ChebClasses fr) (hx : Cox Q U fr) :
    Independent b (fun T => T ⊆ Q) (pattern Q) := by
  sorry

theorem squarefree_independence {F : Filter ℕ} {b : ℕ} {C : ℝ} (H : LargeSieve C)
    (hC : 1 ≤ C) (h : ChebSplit F) (hc : Cyclotomic F) (hr : NarrowRay F) (hb : 2 ≤ b) :
    Independent b Squarefree represented := by
  sorry

end FormPrimes
