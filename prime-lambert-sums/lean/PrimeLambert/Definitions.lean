module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PrimeLambert
open Real Finset
open scoped Topology

def kernel (p : ℕ) : ℝ := if p.Prime then 1 / (2^p - 1 : ℝ) else 0

def series (w : ℕ → ℝ) : ℝ := ∑' p, w p * kernel p

def reduced (d : ℕ) : Finset ℕ := (range d).filter fun a => a.Coprime d

def classSum (d a : ℕ) : ℝ := series fun p => if p % d = a then 1 else 0

def weight {ι : Type} [Fintype ι] (d a : ι → ℕ) (c : ι → ℚ) (p : ℕ) : ℚ :=
  ∑ i, if p % d i = a i then c i else 0

def exceptional (D : ℕ) (w : ℕ → ℚ) : ℚ :=
  ∑ p ∈ D.primeFactors, w p / (2^p - 1 : ℚ)

def bin (m : ℕ) : ℝ := (1/2 : ℝ)^m

def digit (w : ℕ → ℤ) (m : ℕ) : ℤ := ∑ p ∈ m.primeFactors, w p

def tails (w : ℕ → ℤ) (n : ℕ) : ℝ :=
  ∑' k, (digit w (n + (k + 1)) : ℝ) * bin (k + 1)

def Integral (x : ℝ) : Prop := ∃ z : ℤ, x = z

def dilated (w : ℕ → ℤ) (p n : ℕ) : ℝ :=
  ∑' k, (digit w (p*(n+(k+1))) : ℝ) * bin (k+1)

def squares (p n : ℕ) : ℝ :=
  ∑' k, if p^2 ∣ p*(n+(k+1)) then bin (k+1) else 0

def full (V : Finset ℕ) (σ : ℕ → ℤ) (w : ℕ → ℤ) (p t : ℕ → ℕ) : ℝ :=
  ∑ i ∈ V, (σ i : ℝ) * dilated w (p i) (t i)

def penalty (V : Finset ℕ) (σ : ℕ → ℤ) (w : ℕ → ℤ) (p t : ℕ → ℕ) : ℝ :=
  ∑ i ∈ V, (σ i : ℝ) * ((w (p i) : ℝ) * squares (p i) (t i))

def avg (s : Finset ℕ) (f : ℕ → ℝ) : ℝ := (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i

def moment (s : Finset ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ := avg s (fun i => f i ^ k)

def gap (s t : Finset ℕ) (f g : ℕ → ℝ) (k : ℕ) : ℝ :=
  (k.factorial : ℝ)⁻¹ * |moment s f k - moment t g k|

def total (P : Finset ℕ) (Z : ℕ → ℕ → ℝ) (i : ℕ) : ℝ := ∑ p ∈ P, Z p i

def Independent (t P : Finset ℕ) (Z : ℕ → ℕ → ℝ) : Prop :=
  ∀ p ∈ P, ∀ r ⊆ P, p ∉ r → ∀ f g : ℝ → ℝ,
    avg t (fun i => f (Z p i) * g (total r Z i)) =
    avg t (fun i => f (Z p i)) * avg t (fun i => g (total r Z i))

def SymmetricLaw (t : Finset ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, avg t (fun i => g (f i)) = avg t (fun i => g (-f i))

def Flip (V : Finset ℕ) (σ : ℕ → ℤ) (r : ℕ → ℕ) : Prop :=
  (∀ i ∈ V, r i ∈ V) ∧ (∀ i ∈ V, r (r i) = i) ∧ (∀ i ∈ V, σ (r i) = -σ i)

def slot (K : ℕ) (σ w : ℕ → ℤ) (q h i : ℕ) : ℝ :=
  2 * π * (w q : ℝ) * (σ i : ℝ) * bin (K + (h+1))

def actual (K H : ℕ) (V P : Finset ℕ) (σ w : ℕ → ℤ) (p : ℕ → ℕ)
    (m : ℕ → ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ q ∈ P, ∑ h ∈ range H, ∑ i ∈ V,
    if q ∣ p i * (m n i + (K + (h+1))) then slot K σ w q h i else 0

def ResidueLaw (t : Finset ℕ) (f : ℕ → ℝ) (K H : ℕ) (V : Finset ℕ) (σ w : ℕ → ℤ)
    (q : ℕ) : Prop :=
  ∀ g : ℝ → ℝ, avg t (fun j => g (f j)) = g 0 +
    (q : ℝ)⁻¹ * ∑ h ∈ range H, ∑ i ∈ V, (g (slot K σ w q h i) - g 0)

def mass (K H : ℕ) (w : ℕ → ℤ) (q : ℕ) : ℝ :=
  (2 * π * (w q : ℝ))^2 * (1 - (1/4:ℝ)^H) / (3 * 2^K * q)

def Estimates (w : ℕ → ℤ) : Prop :=
  ∃ (s t V P : Finset ℕ) (σ : ℕ → ℤ) (p r : ℕ → ℕ) (m : ℕ → ℕ → ℕ)
      (K H n : ℕ) (Z : ℕ → ℕ → ℝ) (u : ℝ),
    s.Nonempty ∧ t.Nonempty ∧ V.card = 2^K ∧ (∀ i ∈ V, (p i).Prime) ∧
    (∀ q ∈ P, q.Prime) ∧ (∀ i ∈ V, σ i = 1 ∨ σ i = -1) ∧ Flip V σ r ∧
    (avg s (fun j => |full V σ w p (m j) * (2*π) - (u + actual K H V P σ w p m j)|) +
      avg s (fun j => |penalty V σ w p (m j) * (2*π)|) ≤ 1/4) ∧
    Independent t P Z ∧ (∀ q ∈ P, ResidueLaw t (Z q) K H V σ w q) ∧
    (∀ q ∈ P, ∀ i ∈ t, |Z q i| ≤ 1/2) ∧ (8 ≤ ∑ q ∈ P, mass K H w q) ∧
    Even (n+1) ∧ (∑ k ∈ range (n+2), gap s t (actual K H V P σ w p m) (total P Z) k) ≤ 1/8 ∧
    32 * exp (4 * ∑ q ∈ P, mass K H w q) ≤ 2^(n+1)

def ContainsClass (w : ℕ → ℤ) : Prop :=
  ∃ d a, 0 < d ∧ a ∈ reduced d ∧ ∀ p, Nat.Prime p → p % d = a → w p ≠ 0

def ClassEstimates : Prop :=
  ∀ w : ℕ → ℤ, (∃ J : ℝ, ∀ p, |(w p : ℝ)| ≤ J) → ContainsClass w → Estimates w

def Free (d : ℕ) : Prop :=
  ∀ (c : ℕ → ℚ) (u : ℚ), (∑ a ∈ reduced d, (c a : ℝ) * classSum d a) = (u : ℝ) →
    (∀ a ∈ reduced d, c a = 0) ∧ u = 0

def centeredPower (z : ℝ) (s : Finset ℕ) (D X : ℕ → ℕ) (i : ℕ) : ℝ :=
  z ^ (X i) - avg s (fun j => z ^ D j)

def scatter (K H : ℕ) (V : Finset ℕ) (σ w : ℕ → ℤ) (q : ℕ) (R : ℕ × ℕ → ℕ)
    (j : ℕ) : ℝ :=
  ∑ x ∈ (range H) ×ˢ V, if R x = j then slot K σ w q x.1 x.2 else 0

end PrimeLambert
