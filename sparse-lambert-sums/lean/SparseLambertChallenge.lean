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

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset
open scoped Topology

def kernel (b e n : ℕ) : ℝ := (b:ℝ)^(n%e) / ((b:ℝ)^e - 1)

def term (b : ℕ) (a : ℕ → ℤ) (n e : ℕ) : ℝ := (a e : ℝ) * kernel b e n

def series (b : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℝ := ∑' e, term b a n e

def mass (a : ℕ → ℤ) (e : ℕ) : ℝ := |(a e : ℝ)| / e

def Grid (Q : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, (Q:ℝ)*x = z

def increment (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ e ∈ range (n+2), if e ∣ n+1 then a e else 0

def small (d c K : ℕ) : Finset ℕ :=
  (range d).filter fun s => 0 < c*s%d ∧ c*s%d ≤ K

def code (d : ℕ) (I : Finset ℕ) : ℕ := ∑ p ∈ I, d/p

def bad (d c K : ℕ) := small d c K ∪ small d (d-c%d) K

def Fits (e : ℕ) (C : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ p k : ℕ, p.Prime → p^k ∣ e → n ≡ C p [MOD p^k]

def corner (t d s : ℕ) (I : Finset ℕ) (p : ℕ) : ℕ := t + if p ∈ I then d/p*(s%p) else 0

def sign (I : Finset ℕ) : ℤ := (-1)^I.card

def remainder (b d : ℕ) (a : ℕ → ℤ) (I : Finset ℕ) (n e : ℕ) : ℝ :=
  if d ∣ e ∧ ¬ (I = ∅ ∧ e = d) then term b a n e else 0

def value (b : ℕ) (a : ℕ → ℤ) : ℝ := ∑' e, (a e : ℝ) / ((b:ℝ)^e-1)

def subseries (b : ℕ) (A : Set ℕ) : ℝ :=
  ∑' e, A.indicator (fun j => 1/((b:ℝ)^j-1)) e

def doubled (a : ℕ → ℤ) (e : ℕ) : ℤ := if e%2 = 0 then 2*a (e/2) else 0

theorem absolute (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (mass a)) :
    Summable (fun e => |(a e : ℝ) / ((b:ℝ)^e-1)|) := by
  sorry

theorem translate (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (mass a)) (n : ℕ) :
    (b:ℝ) * series b a n - series b a (n+1) = (increment a n : ℝ) := by
  sorry

theorem period (b e M x : ℕ) (hb : 2 ≤ b) (he : 0 < e) :
    ∑ j ∈ range (e/e.gcd M), kernel b e (x + M*j) ≤ kernel b (e.gcd M) x := by
  sorry

theorem sample (a : ℕ → ℤ) (b M x Z : ℕ) (hb : 2 ≤ b) (ha : Summable (mass a))
    (hx : x < M) (hZ : 0 < Z) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hz : L * ∑' j, mass a (j+Z) ≤ δ/2)
    (hc : ∀ g : ℕ, 0 < g → g ∣ M → (g:ℝ)*kernel b g x ≤ L) :
    ∃ n : ℕ, n ≡ x [MOD M] ∧
      |series b a n - ∑ e ∈ range Z, term b a n e| ≤ δ := by
  sorry

theorem avoid (d K : ℕ) (hd : 0 < d)
    (hs : 2^d.primeFactors.card * (K+K) * 2^d.primeFactors.card < d) :
    ∃ s : ℕ, s < d ∧ d.Coprime s ∧ ∀ I ⊆ d.primeFactors, s ∉ bad d (code d I) K := by
  sorry

theorem cancel (b d s t e : ℕ) (a : ℕ → ℤ) (N : Finset ℕ → ℕ)
    (hd : 0 < d) (he : ¬d ∣ e)
    (hn : ∀ I ⊆ d.primeFactors, Fits e (corner t d s I) (N I)) :
    ∑ I ∈ d.primeFactors.powerset, (sign I : ℝ) * term b a (N I) e = 0 := by
  sorry

theorem gap (d K s h e n : ℕ) (I : Finset ℕ) (hd : 0 < d) (hh : h ≤ K)
    (hl : h ≤ d) (he' : 0 < e) (he : d ∣ e) (hs : s < d) (hc : d.Coprime s)
    (hi : I ⊆ d.primeFactors) (hne : I.Nonempty) (hb : s ∉ bad d (code d I) K)
    (hn : Fits e (corner (d-h) d s I) n) : K < e-n%e := by
  sorry

theorem detection (b Q d : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (mass a))
    (hg : Grid Q (series b a 0)) (hd : 1 < d) (h₀ : 2^20 ≤ d.sqrt)
    (hl : 16*256^256 < d) :
    ∃ h : ℕ, 0 < h ∧ h < d ∧ d^3 ≤ b^h ∧ ∃ D : ℝ, Grid Q D ∧
      |D - term b a (d-h) d| * ((b:ℝ)^h * d^3) ≤ d * (1+2 * ∑' j, mass a j) := by
  sorry

theorem vanish (b Q d : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (hQ : 0 < Q)
    (ha : Summable (mass a)) (hg : Grid Q (series b a 0)) (hd : 1 < d)
    (h₀ : 2^20 ≤ d.sqrt) (hl : 16*256^256 < d)
    (hd' : (Q:ℝ)*(1+2 * ∑' j, mass a j) < d) : a d = 0 := by
  sorry

theorem rational_iff (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (mass a)) :
    (∃ q : ℚ, value b a = q) ↔ {e | a e ≠ 0}.Finite := by
  sorry

theorem subseries_converges (b : ℕ) (A : Set ℕ) (hb : 2 ≤ b) :
    Summable (A.indicator (fun j => 1/((b:ℝ)^j-1))) := by
  sorry

theorem difference (b : ℕ) (A B : Set ℕ) (hb : 2 ≤ b)
    (hs : Summable ((symmDiff A B).indicator (fun j => (1:ℝ)/j))) :
    (∃ q : ℚ, subseries b A - subseries b B = q) ↔ (symmDiff A B).Finite := by
  sorry

theorem relations (b m : ℕ) (a : ℕ → ℕ → ℤ) (q : ℕ → ℚ) (hb : 2 ≤ b)
    (ha : ∀ i ∈ range m, Summable (mass (a i))) :
    (∃ r : ℚ, ∑ i ∈ range m, (q i:ℝ) * value b (a i) = r) ↔
      ∃ N : ℕ, ∀ e ≥ N, ∑ i ∈ range m, q i * (a i e : ℚ) = 0 := by
  sorry

theorem plus (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (mass a)) :
    (∃ q : ℚ, (∑' e : ℕ, (a (e+1):ℝ) / ((b:ℝ)^(e+1)+1)) = q) ↔ {e | a e ≠ 0}.Finite := by
  sorry

theorem negative (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (mass a)) :
    (∃ q : ℚ, (∑' e : ℕ, (a e:ℝ) / ((-(b:ℝ))^e-1)) = q) ↔ {e | a e ≠ 0}.Finite := by
  sorry

end SparseLambert
