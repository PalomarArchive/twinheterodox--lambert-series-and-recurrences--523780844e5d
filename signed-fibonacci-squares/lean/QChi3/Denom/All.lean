module

public import QChi3.Statements
public import QChi3.Denom.Descent
public import QChi3.Denom.CaseA
public import QChi3.Denom.CaseB

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

/-!
# Cyclotomic denominators: `Integrality b` ([P] Proposition 5 at `τ = 1/b`)

The generic determinant (formal base `z`, specialising to `b`) has, at every primitive `d`-th
root of unity `ω`, pole order at most `Ebar K M d` (case A: `3 ∤ d`, `CaseA.lean`; case B:
`d = 3e`, `CaseB.lean`). The Gauss descent of `Descent.lean` (adapted from uplift-universal's
`QCatalan/DenominatorDescent.lean`) turns these local bounds into the frozen statement.
-/

open Polynomial Finset
open QZeta3.Generic (regularAt uniformizer)

namespace QChi3.Denom

/-- Local bound at every primitive root of unity (both cases). -/
theorem local_bound {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {ω : 𝕜} {d : ℕ}
    (hω : IsPrimitiveRoot ω d) (hd : 0 < d) (K M i : ℕ) (hMK : M ≤ K) :
    uniformizer ω ^ Ebar K M d * (Delta (RatFunc.X : RatFunc 𝕜) K M).coeff i ∈ regularAt ω := by
  by_cases h3 : d % 3 = 0
  · obtain ⟨e, rfl⟩ : ∃ e, d = 3 * e := ⟨d / 3, by omega⟩
    exact caseB_local hω (by omega) K M i hMK
  · exact caseA_local hω hd h3 K M i hMK

/-- [P] Proposition 5 at `τ = 1/b`: `C_K(b) · Δ_{K,M}(X) ∈ ℤ[1/b][X]`. -/
theorem integrality {b : ℕ} (hb : 2 ≤ b) : Integrality b := by
  intro K M i hMK
  exact integrality_of_local_bounds (𝕜 := ℂ) hb K M i hMK
    (fun d hd ω hω => local_bound hω (mem_Icc.mp hd).1 K M i hMK)

end QChi3.Denom
