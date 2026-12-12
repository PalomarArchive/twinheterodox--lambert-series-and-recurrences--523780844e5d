module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasB.Defs

@[expose] public section

/-!
# The new ingredients, as frozen statements

Numbering: [P] = S. Krisman, *The series ∑ b^{3n}/(b^{2n}−1)^3 is irrational for every integer b ≥ 2*.  The reused ingredients come from `LucasU` at `ε = 1`,
`t = 1/b` (`LucasU.Analytic.decayBound`, `LucasU.NonVan.nonvanishing`); `Good 1 (1/b)` holds for
`b ≥ 2` since `1/2 ≤ φ⁻¹`.

* `BAdicContent b` — [P] Prop 3.1: every coefficient `c` of `Δ_K(X)` at `τ = 1/b` (over `ℚ`) has
  `v_p(c) ≥ G(K) v_p(b)` for every prime `p ∣ b`.
* `IntegralityNew` — [P] Cor 5.3 with the new exponents: `C_K(τ) Δ_{K,τ}` has coefficients in
  `ℤ[τ, τ⁻¹]`, uniformly in every real `τ ≠ 0` that is not a root of unity.
* `CostNew b` — [P] Prop 6.5 with the cubic constant `1055/1000` (the sharp value is `1.0505754…`;
  any constant `< 19/18` suffices).
-/

open Polynomial Finset

namespace LucasB

open LucasInd

/-- [P] Proposition 3.1 (the `b`-adic content). -/
def BAdicContent (c₃ c₁ : ℤ) (b : ℕ) : Prop :=
  ∀ K i p : ℕ, p.Prime → p ∣ b → (Delta 1 1 c₃ c₁ ((b : ℚ)⁻¹) K).coeff i ≠ 0 →
    ((Gc K * multiplicity p b : ℕ) : ℤ) ≤ padicValRat p ((Delta 1 1 c₃ c₁ ((b : ℚ)⁻¹) K).coeff i)

/-- [P] Corollary 5.3 (global denominator with the new exponents), at every real non-root of unity. -/
def IntegralityNew (c₃ c₁ : ℤ) : Prop :=
  ∀ K i : ℕ, ∃ (n : ℕ) (A : ℤ[X]), ∀ τ : ℝ, τ ≠ 0 → (∀ m : ℕ, 0 < m → τ ^ m ≠ 1) →
    aeval τ (CKnew K) * (Delta 1 1 c₃ c₁ τ K).coeff i = aeval τ A / τ ^ n

/-- [P] Proposition 6.5 (size of `C_K(b)`), with cubic constant `1055/1000`. -/
def CostNew (b : ℕ) : Prop :=
  ∃ C : ℝ, ∀ K : ℕ, 1 ≤ K →
    Real.log (aeval (b : ℝ) (CKnew K)) ≤
      (1055 / 1000 : ℝ) * (K : ℝ) ^ 3 * Real.log b + C * (K : ℝ) ^ 2 * (1 + Real.log K) ^ 2

end LucasB
