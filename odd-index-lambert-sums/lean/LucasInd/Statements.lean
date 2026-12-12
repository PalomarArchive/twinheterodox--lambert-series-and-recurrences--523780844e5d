module

/- Adapted from LucasInd at 56f890cf97e2e2a2e260929cf6ce8d6b90476014.
   Ported to Lean 4.36 for the odd-index Lambert argument. See LICENSE and NOTICE. -/
public import LucasInd.Defs

@[expose] public section

-- Generalised from lean_lucasu LucasU/Statements.lean (adds δ and the operator coefficients c₃, c₁).

/-!
# The ingredients, as frozen statements

`Good ε δ t` is the standing hypothesis of the analytic ingredients: `ε = ±1`, `δ = ±1` and `0 < t ≤ φ⁻¹`.
They are stated for every such `t` and every integer pair `(c₃, c₁)`; only `LucasInd.Main` uses that `t` is
the inverse of a quadratic unit and chooses `(c₃, c₁)`.  Numbering: `handoff/fibzeta/indep/PROOF_INDEP.md`
(primed numbers), which is a delta over PROOF_U / PROOF.

* `DecayBound` — Prop 2′: `|Δ_K(Ξ)| ≤ C^{K²} t^{2 b_K}`.
* `ConjBound` — Prop 4′: `|σΔ_K(−Ξ)| ≤ C^{K²} t^{K²(K+1)}`, where `σΔ_K` is the construction at
  `τ = ε/t` (the Galois conjugate of `t` when `t = 1/α`).
* `Integrality` — Lemma 3.1″–Prop 3.4′: `C_K(τ) Δ_{K,τ}` has coefficients in `ℤ[τ, τ⁻¹]`,
  uniformly in every real `τ ≠ 0` that is not a root of unity, for every integer pair `(c₃, c₁)`.
* `CostBound` — Lemma 3.5, Prop 3.6′, with cubic constant `121/100 < 11/9`.
* `Nonvanishing` — Prop 5′ (needs `(c₃, c₁) ≠ (0, 0)`).
* `EntryIdentity` — Lemma 1′ + partial fractions (used by the proof of `DecayBound` only).
-/

open Polynomial Finset

namespace LucasInd

/-- Standing hypothesis: `ε = ±1`, `δ = ±1` and `0 < t ≤ φ⁻¹`. -/
def Good (ε δ : ℤ) (t : ℝ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧ 0 < t ∧ t ≤ Real.goldenRatio⁻¹

/-- Proposition 2′ (real decay). -/
def DecayBound (ε δ c₃ c₁ : ℤ) (t : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 1 ≤ K →
    |(Delta ε δ c₃ c₁ t K).eval (XiR ε δ c₃ c₁ t)| ≤ C ^ (K ^ 2) * t ^ (2 * bK K)

/-- Proposition 4′ (conjugate smallness). -/
def ConjBound (ε δ c₃ c₁ : ℤ) (t : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 1 ≤ K →
    |(Delta ε δ c₃ c₁ ((ε : ℝ) / t) K).eval (-XiR ε δ c₃ c₁ t)| ≤ C ^ (K ^ 2) * t ^ (K ^ 2 * (K + 1))

/-- Proposition 3.4′ (global denominator), at every real non-root of unity. -/
def Integrality (ε δ : ℤ) : Prop :=
  ∀ (c₃ c₁ : ℤ) (K i : ℕ), ∃ (n : ℕ) (A : ℤ[X]), ∀ τ : ℝ, τ ≠ 0 → (∀ m : ℕ, 0 < m → τ ^ m ≠ 1) →
    aeval τ (CKpoly ε δ K) * (Delta ε δ c₃ c₁ τ K).coeff i = aeval τ A / τ ^ n

/-- Proposition 3.6′ (size of `N(C_K(t))`), with cubic constant `121/100`. -/
def CostBound (ε δ : ℤ) (t : ℝ) : Prop :=
  ∃ C : ℝ, ∀ K : ℕ, 1 ≤ K →
    Real.log |aeval t (CKpoly ε δ K) * aeval ((ε : ℝ) / t) (CKpoly ε δ K)| ≤
      (121 / 100 : ℝ) * (K : ℝ) ^ 3 * Real.log t⁻¹ + C * (K : ℝ) ^ 2 * (1 + Real.log K) ^ 2

/-- Proposition 5′ (nonvanishing). -/
def Nonvanishing (ε δ c₃ c₁ : ℤ) (t : ℝ) : Prop :=
  ∀ N : ℕ, ∃ K, N ≤ K ∧ (Delta ε δ c₃ c₁ t K).eval (XiR ε δ c₃ c₁ t) ≠ 0

/-- Lemma 1′ with partial fractions: `L_X(s^k/D_K)` at `τ = t`, `X = Ξ` is `L(s^k/D_K)`. -/
def EntryIdentity (ε δ c₃ c₁ : ℤ) (t : ℝ) : Prop :=
  ∀ K k : ℕ, 1 ≤ K → k ≤ 2 * K →
    nrm ε t K * (mConst ε δ c₃ c₁ t K k + XiR ε δ c₃ c₁ t * mLin ε δ t K k) =
      Lfun ε δ c₃ c₁ t (fun s => s ^ k / DK ε t K s)

end LucasInd
