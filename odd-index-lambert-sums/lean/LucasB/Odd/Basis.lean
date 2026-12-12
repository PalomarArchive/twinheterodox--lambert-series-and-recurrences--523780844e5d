module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
/-
Adapted from LucasU (telaviv/lucas-zeta3-irrationality) LucasU/Denom/Framework.lean.
(That file: generalised from FibZeta/Denom/Framework.lean; adapted from
uplift-universal-inc/qzeta_3-irrationality, lean/QZeta3/PolynomialMomentRank.lean,
lean/QZeta3/LocalGramBounds.lean and lean/QZeta3/CyclotomicLocal.lean (Apache-2.0, Lean formalisation
by F. Solomon Admasu).)
Change: no rank argument. Every row/column weight sum is `≥ 1`, so the polynomial part
`π^{r_i + c_j} L(G_i G_j /ₘ F)` is regular by fact (c) alone (`π ν_l` regular).
-/
public import LucasInd.Denom.Framework

@[expose] public section

/-!
# The local determinant bound in a general basis, without rank correction

`local_bound_of_basis_noRank`: given a basis `G` of polynomials of degree `< K` with regular
coefficients and unit change-of-basis determinant at `ω`, and weights `r, c` with `r i + c j ≥ 1`
that make every scaled pole part regular, `π^{∑ r + ∑ c} · coeff ∈ regularAt ω`.

This is [P] Theorem 4.4 in the form used for the bound `B_ζ` ([P] Theorem 5.1): the polynomial
term (including the `J`-term) has valuation `≥ −1` (`LucasInd.Denom.uniformizer_mul_nu_mem`).
-/

open Polynomial Finset Matrix

namespace LucasB.Odd

open LucasInd LucasInd.Denom

variable (c₃ c₁ : ℤ)

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {ε : ℤ}

local notation "Xr" => (RatFunc.X : RatFunc 𝕜)

/-- The scaled polynomial part is regular as soon as the weight is `≥ 1`. -/
theorem scaled_Lpoly_mem (hε : ε = 1 ∨ ε = -1) (ω : 𝕜) (hω0 : ω ≠ 0) (H : (RatFunc 𝕜)[X])
    (hH : ∀ l, H.coeff l ∈ regularAt ω) (n : ℕ) (hn : 1 ≤ n) :
    uniformizer ω ^ n * Lpoly ε 1 c₃ c₁ Xr H ∈ regularAt ω := by
  have hsum : uniformizer ω ^ n * Lpoly ε 1 c₃ c₁ Xr H =
      uniformizer ω ^ (n - 1) * ∑ l ∈ H.support, H.coeff l * (uniformizer ω * nu ε 1 c₃ c₁ Xr l) := by
    rw [Lpoly, Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro l _
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  rw [hsum]
  exact (regularAt ω).mul_mem ((regularAt ω).pow_mem (uniformizer_mem ω) _)
    ((regularAt ω).sum_mem fun l _ =>
      (regularAt ω).mul_mem (hH l) (uniformizer_mul_nu_mem hε (Or.inl rfl) ω hω0 l))

/-- **Local determinant bound in a general basis**, without the rank correction. -/
theorem local_bound_of_basis_noRank (hε : ε = 1 ∨ ε = -1) (ω : 𝕜) (hω0 : ω ≠ 0) (K : ℕ)
    (G : Fin K → (RatFunc 𝕜)[X])
    (hGcoeff : ∀ i j, (G i).coeff j ∈ regularAt ω)
    (hGdegree : ∀ i, (G i).natDegree < K)
    (hU0 : (polynomialChange K G).det ≠ 0)
    (hUinv : (polynomialChange K G).det⁻¹ ∈ regularAt ω)
    (r c : Fin K → ℕ) (hrc : ∀ i j, 1 ≤ r i + c j)
    (hproper : ∀ i j, C (uniformizer ω ^ (r i + c j)) * properPart ε 1 c₃ c₁ Xr K (G i * G j) ∈
      Polynomial.liftsRing (regularAt ω).subtype) (i : ℕ) :
    uniformizer ω ^ ((∑ i, r i) + (∑ i, c i)) * (Delta ε 1 c₃ c₁ Xr K).coeff i ∈ regularAt ω := by
  classical
  let T := Polynomial.liftsRing (regularAt ω).subtype
  set π := uniformizer ω with hπ
  let H : Fin K → Fin K → (RatFunc 𝕜)[X] := fun i j => (G i * G j) /ₘ F ε Xr K
  have hHcoeff (i j : Fin K) (l : ℕ) : (H i j).coeff l ∈ regularAt ω := by
    apply quotient_coeff_mem (regularAt ω) Xr (inv_w_mem_regularAt hε ω hω0) K
    apply (coeff_mem_iff_lifts (regularAt ω) (G i * G j)).mpr
    exact (Polynomial.liftsRing (regularAt ω).subtype).mul_mem
      ((coeff_mem_iff_lifts _ _).mp (hGcoeff i)) ((coeff_mem_iff_lifts _ _).mp (hGcoeff j))
  let P : Matrix (Fin K) (Fin K) (RatFunc 𝕜)[X] := fun i j =>
    C (π ^ (r i + c j)) * properPart ε 1 c₃ c₁ Xr K (G i * G j)
  let A' : Matrix (Fin K) (Fin K) (RatFunc 𝕜)[X] := fun i j =>
    C (π ^ (r i + c j) * Lpoly ε 1 c₃ c₁ Xr (H i j)) - P i j
  have hA' (i j : Fin K) : A' i j ∈ T :=
    T.sub_mem (C_mem_lifts _ _ (scaled_Lpoly_mem c₃ c₁ hε ω hω0 _ (hHcoeff i j) _ (hrc i j)))
      (hproper i j)
  have hmem : A'.det ∈ T := det_mem_subring T A' hA'
  have heq : A' = Matrix.of fun i j => C π ^ (r i + c j) * unnormalizedGram ε 1 c₃ c₁ Xr K G i j := by
    apply Matrix.ext
    intro i j
    simp only [A', P, H, unnormalizedGram, Matrix.of_apply, momentPolynomial, ← map_pow, mul_sub,
      ← map_mul]
  rw [heq, det_weighted_eq] at hmem
  -- descend through the basis change
  have hnrm : nrm ε Xr K ∈ regularAt ω := by
    unfold nrm
    rw [← inv_pow]
    exact (regularAt ω).mul_mem ((regularAt ω).pow_mem ((regularAt ω).neg_mem
      (regularAt ω).one_mem) K) ((regularAt ω).pow_mem (inv_w_mem_regularAt hε ω hω0) _)
  have hinv := C_mem_lifts _ _ hUinv
  have hm := T.mul_mem (T.pow_mem hinv 2) (T.mul_mem (T.pow_mem (C_mem_lifts _ _ hnrm) K) hmem)
  set E := (∑ i, r i) + (∑ i, c i)
  have hidentity : C ((polynomialChange K G).det⁻¹) ^ 2 *
      (C (nrm ε Xr K) ^ K * (C π ^ E * (unnormalizedGram ε 1 c₃ c₁ Xr K G).det)) =
      C π ^ E * Delta ε 1 c₃ c₁ Xr K := by
    calc _ = C π ^ E * (C ((polynomialChange K G).det⁻¹) ^ 2 *
          (normalizedGram ε 1 c₃ c₁ Xr K G).det) := by
          rw [det_normalizedGram_eq]
          ring
      _ = _ := by
        rw [det_normalizedGram Xr K G hGdegree]
        have hc : C ((polynomialChange K G).det⁻¹) ^ 2 * C ((polynomialChange K G).det) ^ 2 =
            (1 : (RatFunc 𝕜)[X]) := by
          rw [← mul_pow, ← map_mul, inv_mul_cancel₀ hU0, map_one, one_pow]
        rw [← mul_assoc (C ((polynomialChange K G).det⁻¹) ^ 2), hc, one_mul]
  rw [hidentity] at hm
  have hcoeff := (coeff_mem_iff_lifts (regularAt ω) _).mpr hm i
  simpa only [← map_pow, Polynomial.coeff_C_mul] using hcoeff

end LucasB.Odd
