module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset
open scoped Classical

def primePart (a : ℕ → ℤ) (p : ℕ) : ℤ := if p.Prime then a p else 0

def atPower (b j : ℕ) (a : ℕ → ℤ) : ℝ :=
  ∑' p, (primePart a p : ℝ) / ((b:ℝ)^(j*p)-1)

def powers (b : ℕ) (I : Finset ℕ) (a : ℕ → ℕ → ℤ) : ℝ :=
  ∑ j ∈ I, atPower b j (a j)

def stops (I : Finset ℕ) (a : ℕ → ℕ → ℤ) : Prop :=
  ∃ N : ℕ, ∀ p > N, Nat.Prime p → ∀ j ∈ I, a j p = 0

def reciprocal (a : ℕ → ℤ) (p : ℕ) : ℝ := if p.Prime ∧ a p ≠ 0 then 1/(p:ℝ) else 0

def active (c : ℕ → ℕ → ℤ) (p : ℕ) : Prop := Nat.Prime p ∧ ∃ k, c p k ≠ 0

def cost (c : ℕ → ℕ → ℤ) (p : ℕ) : ℝ := if active c p then 1/(p:ℝ) else 0

def Regular (D : ℕ) (J : ℝ) (c : ℕ → ℕ → ℤ) : Prop :=
  0 < D ∧ 0 < J ∧ (∀ p k, |(c p k:ℝ)| ≤ J) ∧
  ∀ p i j, i ≡ j [MOD D] → c p i = c p j

def digit (c : ℕ → ℕ → ℤ) (m : ℕ) : ℤ := ∑ p ∈ m.primeFactors, c p m

def tail (r : ℝ) (c : ℕ → ℕ → ℤ) (n : ℕ) : ℝ :=
  ∑' i : ℕ, (digit c (n+(i+1)):ℝ) * r^(i+1)

def whole (x : ℝ) : Prop := ∃ z : ℤ, x = z

def choosePrimes (P : Set ℕ) (p : ℕ) : ℤ := if p ∈ P then 1 else 0

def numerators (b d : ℕ) (a : ℕ → ℕ → ℤ) : ℝ :=
  ∑' p, (∑ i ∈ range d, (primePart (a i) p:ℝ)*((b:ℝ)^p)^i) / ((b:ℝ)^(d*p)-1)

def projection (k : ℕ) (t : ℕ × ℕ × ℤ) : ℤ :=
  if k=0 then t.1 else (k:ℤ)*t.1-t.2.1

def balanced (k : ℕ) (S : Finset (ℕ × ℕ × ℤ)) : Prop :=
  ∀ f : ℤ → ℝ, ∑ t ∈ S, (t.2.2:ℝ) * f (projection k t) = 0

def uniqueDigits (L k : ℕ) (S : Finset (ℕ × ℕ × ℤ)) : Prop :=
  (∀ t ∈ S, 0 ≤ projection k t ∧ projection k t < L) ∧
  Set.InjOn (projection k) (S : Set (ℕ × ℕ × ℤ))

def bounded (K : ℕ) (S : Finset (ℕ × ℕ × ℤ)) : Prop :=
  ∀ i ∈ S, i.2.1 ≤ K*i.1 ∧ |i.2.2| = 1

open Polynomial

def cofactor (d m : ℕ) : ℤ[X] := ∏ j ∈ d.divisors.erase m, cyclotomic j ℤ

def cycValue (b m : ℕ) (a : ℕ → ℤ) : ℝ :=
  ∑' p, (primePart a p:ℝ) / (cyclotomic m ℝ).eval ((b:ℝ)^p)

theorem power_converges (b j : ℕ) (a : ℕ → ℤ) (J : ℝ) (hb : 2 ≤ b) (hj : 0 < j)
    (hw : ∀ p, Nat.Prime p → |(a p:ℝ)| ≤ J) :
    Summable (fun p => (primePart a p:ℝ) / ((b:ℝ)^(j*p)-1)) := by
  sorry

theorem summable_case (I : Finset ℕ) (b : ℕ) (a : ℕ → ℕ → ℤ) (J : ℝ)
    (hb : 2 ≤ b) (hI : ∀ j ∈ I, 0 < j)
    (hw : ∀ j ∈ I, ∀ p, Nat.Prime p → |(a j p:ℝ)| ≤ J)
    (ha : ∀ j ∈ I, Summable (reciprocal (a j))) :
    (∃ r : ℚ, powers b I a = r) ↔ stops I a := by
  sorry

theorem rational_powers (b : ℕ) (I : Finset ℕ) (a : ℕ → ℕ → ℤ) (J : ℝ) (hb : 2 ≤ b)
    (hI : ∀ j ∈ I, 0 < j) (hw : ∀ j ∈ I, ∀ p, Nat.Prime p → |(a j p:ℝ)| ≤ J) :
    (∃ q : ℚ, powers b I a = q) ↔ stops I a := by
  sorry

theorem independent_powers (b : ℕ) (I : Finset ℕ) (P : ℕ → Set ℕ)
    (q : ℕ → ℚ) (r : ℚ) (hb : 2 ≤ b) (hI : ∀ j ∈ I, 0 < j)
    (hp : ∀ j ∈ I, (P j).Infinite ∧ ∀ p ∈ P j, Nat.Prime p)
    (h : (r:ℝ) + ∑ j ∈ I, (q j:ℝ) * atPower b j (choosePrimes (P j)) = 0) :
    r = 0 ∧ ∀ j ∈ I, q j = 0 := by
  sorry

theorem tail_converges (D : ℕ) (r J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    Summable (fun i : ℕ => (digit c (n+(i+1)):ℝ)*r^(i+1)) := by
  sorry

theorem configuration (g L C : ℕ) (hg : 0 < g) (hC : 10*(L+1) ≤ C) :
    ∃ S : Finset (ℕ × ℕ × ℤ), S.card = 12^g ∧ bounded (4*g) S ∧
      (∑ i ∈ S, i.2.2) = 0 ∧
      (∀ k, 0 < k → k ≤ 4*g → balanced k S) ∧
      ∀ k, k ≤ L → (k=0 ∨ 4*g < k) → uniqueDigits (C^(2*g)) k S := by
  sorry

theorem integral_cost (D b : ℕ) (r J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hr : 0 < r) (hr' : r ≤ 1/2) (hbr : (b:ℝ)*r = 1) (h : whole (tail r c 0)) :
    Summable (cost c) := by
  sorry

theorem rational_cost (D b : ℕ) (r J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hr : 0 < r) (hr' : r ≤ 1/2) (hbr : (b:ℝ)*r = 1)
    (h : ∃ q : ℚ, tail r c 0 = q) : Summable (cost c) := by
  sorry

theorem integral_finite (D b : ℕ) (J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hb : 2 ≤ b) (h : whole (tail (b:ℝ)⁻¹ c 0)) : {p | active c p}.Finite := by
  sorry

theorem finite_rational (D b : ℕ) (J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hb : 2 ≤ b) (hf : {p | active c p}.Finite) :
    ∃ q : ℚ, tail (b:ℝ)⁻¹ c 0 = q := by
  sorry

theorem periodic_criterion (D b : ℕ) (J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hb : 2 ≤ b) : (∃ q : ℚ, tail (b:ℝ)⁻¹ c 0 = q) ↔ {p | active c p}.Finite := by
  sorry

theorem numerator_converges (b d : ℕ) (a : ℕ → ℕ → ℤ) (J : ℝ) (hb : 2 ≤ b) (hd : 0 < d)
    (hw : ∀ i < d, ∀ p, Nat.Prime p → |(a i p:ℝ)| ≤ J) :
    Summable (fun p => (∑ i ∈ range d, (primePart (a i) p:ℝ)*((b:ℝ)^p)^i) /
      ((b:ℝ)^(d*p)-1)) := by
  sorry

theorem rational_numerators (b d : ℕ) (a : ℕ → ℕ → ℤ) (J : ℝ) (hb : 2 ≤ b) (hd : 0 < d)
    (hw : ∀ i < d, ∀ p, Nat.Prime p → |(a i p:ℝ)| ≤ J) :
    (∃ q : ℚ, numerators b d a = q) ↔ stops (range d) a := by
  sorry

theorem cofactor_independent (d : ℕ) (I : Finset ℕ) (z : ℕ → ℤ) (hd : 0 < d)
    (hI : ∀ m ∈ I, 0 < m) (hv : ∀ m ∈ I, m ∣ d)
    (hz : ∀ i < d, ∑ m ∈ I, z m * (cofactor d m).coeff i = 0) :
    ∀ m ∈ I, z m = 0 := by
  sorry

theorem cyc_converges (b m : ℕ) (a : ℕ → ℤ) (J : ℝ) (hb : 2 ≤ b) (hm : 0 < m)
    (hw : ∀ p, Nat.Prime p → |(a p:ℝ)| ≤ J) :
    Summable (fun p => (primePart a p:ℝ) / (cyclotomic m ℝ).eval ((b:ℝ)^p)) := by
  sorry

theorem rational_cyclotomic (b : ℕ) (I : Finset ℕ) (a : ℕ → ℕ → ℤ) (J : ℝ) (hb : 2 ≤ b)
    (hI : ∀ m ∈ I, 0 < m) (hw : ∀ m ∈ I, ∀ p, Nat.Prime p → |(a m p:ℝ)| ≤ J) :
    (∃ q : ℚ, ∑ m ∈ I, cycValue b m (a m) = q) ↔ stops I a := by
  sorry

theorem independent_cyclotomic (b : ℕ) (I : Finset ℕ) (P : ℕ → Set ℕ)
    (q : ℕ → ℚ) (r : ℚ) (hb : 2 ≤ b) (hI : ∀ m ∈ I, 0 < m)
    (hp : ∀ m ∈ I, (P m).Infinite ∧ ∀ p ∈ P m, Nat.Prime p)
    (h : (r:ℝ) + ∑ m ∈ I, (q m:ℝ) * cycValue b m (choosePrimes (P m)) = 0) :
    r = 0 ∧ ∀ m ∈ I, q m = 0 := by
  sorry

end PrimePowersLambert
