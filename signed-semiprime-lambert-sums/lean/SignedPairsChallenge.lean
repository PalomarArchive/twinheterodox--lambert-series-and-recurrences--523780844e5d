module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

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


variable {ι : Type} {b : ℕ}
open Filter

theorem signed_pairs (hb : 2 ≤ b) : criterion b := by
  sorry

theorem symmetric_difference (hb : 2 ≤ b) (E F : Set ℕ)
    (he : ∀ i ∈ E, admissible i) (hf : ∀ i ∈ F, admissible i) :
    (∃ q : ℚ, (q:ℝ) = series b E - series b F) ↔ ((E \ F) ∪ (F \ E)).Finite := by
  sorry

theorem relation (hb : 2 ≤ b) (E : ι → Set ℕ) (he : ∀ i n, n ∈ E i → admissible n)
    (hi : ∀ i, (E i).Infinite) (hd : ∀ i j, i ≠ j → (E i ∩ E j).Finite)
    (I : Finset ι) (w : ι → ℚ) (r : ℚ) (h : (∑ i ∈ I, w i • series b (E i)) = (r:ℝ)) :
    ∀ i ∈ I, w i = 0 := by
  sorry

theorem almost_disjoint (hb : 2 ≤ b) (E : ι → Set ℕ) (he : ∀ i n, n ∈ E i → admissible n)
    (hi : ∀ i, (E i).Infinite) (hd : ∀ i j, i ≠ j → (E i ∩ E j).Finite) :
    LinearIndependent ℚ (fun o : Option ι => o.casesOn' (1:ℝ) (fun i => series b (E i))) := by
  sorry

def qr (restrict square : Bool) : Set ℕ :=
  {n | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ n = p*q ∧
      (restrict = true → p % 4 = 1 ∧ q % 4 = 1) ∧ (IsSquare (p : ZMod q) ↔ square = true)}

theorem qr_unbounded (u s : Bool) : (qr u s).Infinite := by
  sorry

theorem qr_separate (u : Bool) {s t : Bool} (hn : s ≠ t) :
    qr u s ∩ qr u t = ∅ := by
  sorry

theorem qr_independent {b : ℕ} (hb : 2 ≤ b) (u : Bool) :
    LinearIndependent ℚ (fun o : Option Bool => o.casesOn' (1:ℝ)
      (fun s => series b (qr u s))) := by
  sorry

def signs (m : ℕ) := bit (qr false true) m - bit (qr false false) m

def divisorLoad (T n : ℕ) : ℝ :=
  ∑ m ∈ n.divisors.filter (fun d => T < d), (|signs m|:ℝ)

theorem sign_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hh : 2 < p) (hlt : p < q) :
    signs (p*q) = if IsSquare (p : ZMod q) then 1 else -1 := by
  sorry

theorem divergent_signs : ¬Summable (fun m => (|signs m|:ℝ)/m) := by
  sorry

theorem large_moments (T : ℕ) {a : ℝ} (ha : 0 < a) {x : ℝ}
    (hx : x < (1-Real.exp (-1))^2) :
    ∀ᶠ X : ℕ in atTop, x < (∑ n ∈ Icc 1 X, (divisorLoad T n)^a)/(X:ℝ) := by
  sorry

theorem separate_rows {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp' : p % 4 = 1) (hr' : r % 4 = 1) (hpr : p ≠ r) (N : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 1 ∧ N < q ∧ p < q ∧ r < q ∧
      signs (p*q) = 1 ∧ signs (r*q) = -1 := by
  sorry

theorem no_colors {α : Type} [Finite α] (color : ℕ → α) (w : α → α → ℤ) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧
      {q : ℕ | q.Prime ∧ q % 4 = 1 ∧ p < q ∧ signs (p*q) ≠ w (color p) (color q)}.Infinite := by
  sorry

end SignedPairs
