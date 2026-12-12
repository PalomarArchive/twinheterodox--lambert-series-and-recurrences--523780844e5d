module

public import QChi3.Defs

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

/-!
# The ingredients, as frozen statements

[P] = the proof sketch behind the paper (numbering: `README.md`, "Numbering").

* `DecayBound b` — [P] Prop 2: `|Δ_{K,M}(ξ)| ≤ C^{K²} b^{−bK K}` uniformly in `M ≤ K`.
* `Nonvanishing b` — [P] Prop 3: `Δ_{K,⌊7K/8⌋}(ξ) ≠ 0` for infinitely many `K`.
* `BAdicContent b` — [P] Prop 4: `v_p(c) ≥ (3/2)M(M+1)(K−1) v_p(b)` for every coefficient `c ≠ 0` and `p ∣ b`.
* `Integrality b` — [P] Prop 5 at `τ = 1/b`: `C_K(b)·c ∈ ℤ[1/b]` for every coefficient `c`.
* `Cost b` — [P] Lemma 6 with the weaker cubic constant `138/100` (sharp value `1.3412884…`; the assembly needs any
  constant `< 1/4 + (3/2)(7/8)² = 1.3984375`).

**This file is frozen: workers must not edit it.** If a statement is false or unprovable as stated, stop and report.
-/

open Polynomial Finset

namespace QChi3

/-- [P] Proposition 2 (real decay), uniform in the number of poles `M ≤ K`. -/
def DecayBound (b : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K M : ℕ, 1 ≤ K → M ≤ K →
    |DeltaR b K M (xi b)| ≤ C ^ (K ^ 2) / (b : ℝ) ^ bK K

/-- [P] Proposition 3 (nonvanishing along `M = ⌊7K/8⌋`). -/
def Nonvanishing (b : ℕ) : Prop :=
  ∀ N : ℕ, ∃ K, N ≤ K ∧ DeltaR b K (Mk K) (xi b) ≠ 0

/-- [P] Proposition 4 (base-`b` content). -/
def BAdicContent (b : ℕ) : Prop :=
  ∀ K M i p : ℕ, p.Prime → p ∣ b → M ≤ K → (Delta b K M).coeff i ≠ 0 →
    ((contentExp K M * multiplicity p b : ℕ) : ℤ) ≤ padicValRat p ((Delta b K M).coeff i)

/-- [P] Proposition 5 at `τ = 1/b` (cyclotomic denominators). -/
def Integrality (b : ℕ) : Prop :=
  ∀ K M i : ℕ, M ≤ K → ∃ (m : ℕ) (z : ℤ), (CK b K M : ℚ) * (Delta b K M).coeff i * (b : ℚ) ^ m = z

/-- [P] Lemma 6 (size of `C_K(b)`), with cubic constant `138/100`. -/
def Cost (b : ℕ) : Prop :=
  ∃ C : ℝ, ∀ K : ℕ, 1 ≤ K →
    Real.log (CK b K (Mk K) : ℝ) ≤
      (138 / 100 : ℝ) * (K : ℝ) ^ 3 * Real.log b + C * (K : ℝ) ^ 2 * (1 + Real.log K) ^ 2

end QChi3
