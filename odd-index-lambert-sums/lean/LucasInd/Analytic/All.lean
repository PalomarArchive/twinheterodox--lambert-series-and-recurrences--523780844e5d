module

/- Adapted from LucasInd at 56f890cf97e2e2a2e260929cf6ce8d6b90476014.
   Ported to Lean 4.36 for the odd-index Lambert argument. See LICENSE and NOTICE. -/
/-
Generalised from lean_lucasu LucasU/Analytic/All.lean (sign δ of ρ, operator c₃θ(θ+1)+c₁).
Generalised from lean_fibzeta FibZeta/Analytic/All.lean (ε = ±1, general t).
-/
public import LucasInd.Analytic.Entry
public import LucasInd.Analytic.Decay

@[expose] public section

/-!
# The analytic ingredients: `LucasInd.Analytic.entryIdentity`, `LucasInd.Analytic.decayBound`

Both hold for every `ε, δ = ±1`, every `0 < t ≤ φ⁻¹` (`Good ε δ t`) and every integer pair
`(c₃, c₁)`; the constant of `decayBound` is `4096 (|c₃| + |c₁| + 1)`, independent of `(ε, δ, t)`.
-/

namespace LucasInd.Analytic

/-- **Entry identity** (PROOF_INDEP Lemma 1′ + partial fractions). -/
theorem entryIdentity {ε δ : ℤ} {t : ℝ} (h : Good ε δ t) (c₃ c₁ : ℤ) :
    EntryIdentity ε δ c₃ c₁ t := by
  have := fact_sign_left h
  have := fact_sign_right h
  have := fact_goodT h
  intro K k _ _
  exact (hasL_fraction_DK K k).tsum_eq.symm

/-- **Proposition 2′** (real decay): `|Δ_K(Ξ)| ≤ (4096 (|c₃| + |c₁| + 1))^{K²} t^{2 b_K}`. -/
theorem decayBound {ε δ : ℤ} {t : ℝ} (h : Good ε δ t) (c₃ c₁ : ℤ) : DecayBound ε δ c₃ c₁ t := by
  have := fact_sign_left h
  have := fact_sign_right h
  have := fact_goodT h
  exact decayBound_of_fact

end LucasInd.Analytic
