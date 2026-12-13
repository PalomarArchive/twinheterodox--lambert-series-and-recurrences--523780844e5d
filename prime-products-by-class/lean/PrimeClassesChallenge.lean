module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset Filter
open scoped Classical
variable {ι : Type} [Fintype ι]

def separated (C : ι → Set ℕ) : Prop :=
  ∀ i j p, p ∈ C i → p ∈ C j → i=j

def factors (C : ι → Set ℕ) (n : ℕ) (i : ι) :=
  n.primeFactors.filter (fun p ↦ p ∈ C i)

def counts (C : ι → Set ℕ) (n : ℕ) (i : ι) := (factors C n i).card

def layer (C : ι → Set ℕ) (j : ι → ℕ) (n : ℕ) : Prop :=
  Squarefree n ∧ (∀ p ∈ n.primeFactors, ∃ i, p ∈ C i) ∧ counts C n = j

def products (C : ι → Set ℕ) (b : ℕ) (j : ι → ℕ) : ℝ :=
  ∑' m : ℕ, if layer C j m then 1/((b:ℝ)^m - 1) else 0

def ways (j x : ι → ℕ) := ∏ i, (x i).choose (j i)

def primesOnly (C : ι → Set ℕ) := ∀ i, ∀ p ∈ C i, Nat.Prime p

def deg (j : ι → ℕ) := ∑ i, j i

def harmonic (P : Set ℕ) (x : ℕ) : ℝ :=
  ∑ p ∈ (Iic x).filter (fun p => p ∈ P), (p:ℝ)⁻¹

variable (C : ι → Set ℕ)

def binomTerm (r : ℝ) (j : ι → ℕ) (i : ℕ) : ℝ :=
  (ways j (counts C (i+1)) : ℝ)*r^(i+1)

variable {C}

theorem coefficient (sep : separated C) (n : ℕ) (j : ι → ℕ) (hn : n ≠ 0) :
    (n.divisors.filter (layer C j)).card = ways j (counts C n) := by sorry

theorem convergence (sep : separated C) (b : ℕ) (j : ι → ℕ) (hb : 2 ≤ b) :
    Summable (fun m => if layer C j m then 1/((b:ℝ)^m-1) else 0) ∧
      Summable (binomTerm C (b:ℝ)⁻¹ j) := by sorry

theorem expansion (sep : separated C) (b : ℕ) (j : ι → ℕ) (hb : 2 ≤ b) :
    products C b j = ∑' i, binomTerm C (b:ℝ)⁻¹ j i := by sorry

theorem independent (sep : separated C) (hp : primesOnly C) (hi : ∀ i, (C i).Infinite)
    (b : ℕ) (I : Finset (ι → ℕ)) (q : (ι → ℕ) → ℚ) (r : ℚ)
    (hb : 2 ≤ b) (hj : ∀ j ∈ I, j ≠ 0)
    (h : (r:ℝ) + ∑ j ∈ I, (q j:ℝ)*products C b j = 0) :
    r = 0 ∧ ∀ j ∈ I, q j = 0 := by sorry

theorem growing (sep : separated C) (hp : primesOnly C)
    (hg : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop,
      ∀ i, δ * Real.log (Real.log (Real.log x)) ≤ harmonic (C i) x)
    (b : ℕ) (I : Finset (ι → ℕ)) (q : (ι → ℕ) → ℚ) (r : ℚ)
    (hb : 2 ≤ b) (hj : ∀ j ∈ I, j ≠ 0)
    (h : (r:ℝ) + ∑ j ∈ I, (q j:ℝ)*products C b j = 0) :
    r = 0 ∧ ∀ j ∈ I, q j = 0 := by sorry

theorem difference (sep : separated C) (hp : primesOnly C) (hi : ∀ i, (C i).Infinite)
    (b : ℕ) (hb : 2 ≤ b) (j k : ι → ℕ) (hj : j ≠ 0) (hk : k ≠ 0) (hne : j ≠ k) (q : ℚ) :
    Irrational (products C b j - (q:ℝ)*products C b k) := by sorry

variable {D : ℕ} [NeZero D]

def classes (D : ℕ) (i : (ZMod D)ˣ) := {p : ℕ | p.Prime ∧ (p:ZMod D) = (i:ZMod D)}

def label (j : (ZMod D)ˣ → ℕ) := (deg j,∏ i, i^(j i))

def group (k : ℕ × (ZMod D)ˣ) :=
  (Fintype.piFinset (fun _ : (ZMod D)ˣ => range (k.1+1))).filter (fun j => label j = k)

def congruent (k : ℕ × (ZMod D)ˣ) (m : ℕ) :=
  Squarefree m ∧ m.primeFactors.card = k.1 ∧ (m:ZMod D) = k.2

def residueSum (b : ℕ) (k : ℕ × (ZMod D)ˣ) : ℝ :=
  ∑' m : ℕ, if congruent k m then 1/((b:ℝ)^m-1) else 0

theorem grouped (b : ℕ) (hb : 2 ≤ b) (k : ℕ × (ZMod D)ˣ) :
    residueSum b k = ∑ j ∈ group k, products (classes D) b j := by sorry

theorem residue_independent (D : ℕ) [NeZero D] (b : ℕ) (I : Finset (ℕ × (ZMod D)ˣ))
    (q : (ℕ × (ZMod D)ˣ) → ℚ) (r : ℚ) (hb : 2 ≤ b) (hk : ∀ k ∈ I, 0 < k.1)
    (h : (r:ℝ) + ∑ k ∈ I, (q k:ℝ)*residueSum b k = 0) :
    r = 0 ∧ ∀ k ∈ I, q k = 0 := by sorry

theorem mixed : Irrational (residueSum 2 (2,(-1 : (ZMod 4)ˣ))) := by sorry

end PrimeClasses
