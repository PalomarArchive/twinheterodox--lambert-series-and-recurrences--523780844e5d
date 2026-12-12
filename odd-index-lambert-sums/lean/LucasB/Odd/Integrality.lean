module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
/-
Adapted from LucasU (telaviv/lucas-zeta3-irrationality) LucasU/Denom/Descent.lean (`CKpoly_map`, `uniformizer_pow_dvd_CKpoly`,
`CKpoly_mul_regular`, `exists_integer_laurent`, `integrality_of_local_bounds`).
(That file: generalised from FibZeta/Denom/Descent.lean; adapted from
uplift-universal-inc/qzeta_3-irrationality, lean/QZeta3/IntegerFractions.lean,
lean/QZeta3/LocalPoleDescent.lean, lean/QZeta3/DenominatorDescent.lean and
lean/QZeta3/GenericEvaluation.lean (Apache-2.0, Lean formalisation by F. Solomon Admasu).)
Change: `CKnew`/`bNew` in place of `CKpoly`/`nExp`, at `ε = 1` and over `ℂ`.
-/
public import LucasInd.Denom.Descent
public import LucasB.Statements
public import LucasB.Odd.Bounds

@[expose] public section

/-!
# [P] Corollary 5.3: `C_K(τ) Δ_{K,τ}` has coefficients in `ℤ[τ, τ⁻¹]` (new exponents)

`integralityNew_of_local_bounds : LocalBoundsNew → IntegralityNew c₃ c₁` is the descent of
`LucasInd.Denom.integrality_of_local_bounds` with the clearing polynomial `CKnew K`.
`integralityNew heven : IntegralityNew c₃ c₁`, where `heven` is the even cap `3K` (the exact statement of
`LucasB.Even.even_cap`).
-/

open Polynomial Finset

namespace LucasB.Odd

open LucasInd LucasInd.Denom

variable (c₃ c₁ : ℤ)

theorem CKnew_map (K : ℕ) :
    (CKnew K).map (Int.castRingHom ℂ) = ∏ d ∈ Icc 1 (4 * K), (cyclotomic d ℂ) ^ bNew K d := by
  simp [CKnew, Polynomial.map_prod, Polynomial.map_cyclotomic]

theorem uniformizer_pow_dvd_CKnew (K d : ℕ) (hd : d ∈ Icc 1 (4 * K))
    (ω : ℂ) (hω : IsPrimitiveRoot ω d) :
    (X - C ω) ^ bNew K d ∣ (CKnew K).map (Int.castRingHom ℂ) := by
  rw [CKnew_map]
  exact (pow_dvd_pow_of_dvd
    (Polynomial.dvd_iff_isRoot.mpr (hω.isRoot_cyclotomic (mem_Icc.mp hd).1)) _).trans
    (Finset.dvd_prod_of_mem (fun e => (cyclotomic e ℂ) ^ bNew K e) hd)

theorem CKnew_mul_regular (hb : LocalBoundsNew c₃ c₁) (K i : ℕ) (ω : ℂ) (hω : ω ≠ 0) :
    intPolynomialMap (𝕜 := ℂ) (CKnew K) * (Delta 1 1 c₃ c₁ (RatFunc.X : RatFunc ℂ) K).coeff i ∈
      regularAt ω := by
  classical
  by_cases hroot : ∃ n ∈ Icc 1 (4 * K), ω ^ n = 1
  · obtain ⟨n, hn, hpow⟩ := hroot
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    have hdpos : 0 < orderOf ω := Nat.pos_of_dvd_of_pos hdvd (mem_Icc.mp hn).1
    have hd : orderOf ω ∈ Icc 1 (4 * K) :=
      mem_Icc.mpr ⟨hdpos, (Nat.le_of_dvd (mem_Icc.mp hn).1 hdvd).trans (mem_Icc.mp hn).2⟩
    obtain ⟨A, hA⟩ := uniformizer_pow_dvd_CKnew K (orderOf ω) hd ω (IsPrimitiveRoot.orderOf ω)
    have hr := (regularAt ω).mul_mem (polynomial_mem_regularAt ω A)
      (hb K i (orderOf ω) hd ω (IsPrimitiveRoot.orderOf ω))
    convert hr using 1
    rw [intPolynomialMap_apply, hA, map_mul, map_pow]
    simp only [uniformizer]
    ring
  · push Not at hroot
    exact (regularAt ω).mul_mem (polynomial_mem_regularAt ω _)
      ((localizationData_of_not_root (Or.inl rfl) (Or.inl rfl) ω hω K hroot).Delta_coeff_mem i)

/-- Global Gauss descent. -/
theorem exists_integer_laurent_new (hb : LocalBoundsNew c₃ c₁) (K i : ℕ) :
    ∃ m : ℕ, ∃ A : ℤ[X],
      intPolynomialMap (𝕜 := ℂ) (X ^ m) *
        (intPolynomialMap (CKnew K) * (Delta 1 1 c₃ c₁ (RatFunc.X : RatFunc ℂ) K).coeff i) =
          intPolynomialMap A := by
  set x := intPolynomialMap (𝕜 := ℂ) (CKnew K) * (Delta 1 1 c₃ c₁ (RatFunc.X : RatFunc ℂ) K).coeff i
  have hx : x ∈ integerMonicFractions := integerMonicFractions.mul_mem
    (integerPolynomial_mem _) (Delta_coeff_integerMonicFraction (Or.inl rfl) (Or.inl rfl) K i)
  obtain ⟨m, P, hP⟩ := exists_polynomial_multiple_of_regular x
    (fun ω hω => CKnew_mul_regular c₃ c₁ hb K i ω hω)
  have hP' : intPolynomialMap (𝕜 := ℂ) (X ^ m) * x = algebraMap ℂ[X] (RatFunc ℂ) P := by
    simpa [intPolynomialMap] using hP
  obtain ⟨A, hA⟩ := polynomial_of_integerMonicFraction _
    (integerMonicFractions.mul_mem (integerPolynomial_mem _) hx) P hP'
  exact ⟨m, A, hA⟩

/-- **[P] Corollary 5.3**, assuming the local bounds with exponent `bNew`. -/
theorem integralityNew_of_local_bounds (hb : LocalBoundsNew c₃ c₁) : IntegralityNew c₃ c₁ := by
  intro K i
  obtain ⟨m, A, hA⟩ := exists_integer_laurent_new c₃ c₁ hb K i
  refine ⟨m, A, fun τ hτ0 hτ1 => ?_⟩
  have hτ0' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ0
  have hloc := localizationData_of_not_root (Or.inl rfl) (Or.inl rfl) (τ : ℂ) hτ0' K
    (fun n hn => complex_pow_ne_one hτ1 n (mem_Icc.mp hn).1)
  let R := regularAt (τ : ℂ)
  let u : R := ⟨intPolynomialMap (X ^ m), polynomial_mem_regularAt _ _⟩
  let v : R := ⟨intPolynomialMap (CKnew K), polynomial_mem_regularAt _ _⟩
  let c : R := ⟨(Delta 1 1 c₃ c₁ (RatFunc.X : RatFunc ℂ) K).coeff i, hloc.Delta_coeff_mem i⟩
  let a : R := ⟨intPolynomialMap A, polynomial_mem_regularAt _ _⟩
  have he : u * (v * c) = a := Subtype.ext hA
  have heval := congrArg (localEval (τ : ℂ)) he
  rw [map_mul, map_mul] at heval
  have hc : localEval (τ : ℂ) c = ((Delta 1 1 c₃ c₁ τ K).coeff i : ℂ) := by
    have h1 := Specialization.specialize_Delta_coeff (c₃ := c₃) (c₁ := c₁) hloc (localEval (τ : ℂ)) i
    rw [show localEval (τ : ℂ) ⟨RatFunc.X, hloc.base_mem⟩ = (τ : ℂ) from localEval_base _] at h1
    rw [show c = ⟨(Delta 1 1 c₃ c₁ (RatFunc.X : RatFunc ℂ) K).coeff i, hloc.Delta_coeff_mem i⟩ from rfl, h1]
    have h2 := congrArg (fun f : ℂ[X] => f.coeff i)
      (Specialization.map_Delta (δ := 1) (c₃ := c₃) (c₁ := c₁) (Or.inl rfl) Complex.ofRealHom τ K)
    simp only [Polynomial.coeff_map, Complex.ofRealHom_eq_coe] at h2
    exact h2.symm
  rw [hc, show u = ⟨intPolynomialMap (X ^ m), _⟩ from rfl, localEval_intPolynomialMap,
    show v = ⟨intPolynomialMap (CKnew K), _⟩ from rfl, localEval_intPolynomialMap,
    show a = ⟨intPolynomialMap A, _⟩ from rfl, localEval_intPolynomialMap] at heval
  have hreal : τ ^ m * (aeval τ (CKnew K) * (Delta 1 1 c₃ c₁ τ K).coeff i) = aeval τ A := by
    have e1 : (aeval (τ : ℂ) (X ^ m : ℤ[X])) = ((τ ^ m : ℝ) : ℂ) := by simp
    have e2 : aeval (τ : ℂ) (CKnew K) = ((aeval τ (CKnew K) : ℝ) : ℂ) :=
      aeval_algebraMap_apply ℂ τ (CKnew K)
    have e3 : aeval (τ : ℂ) A = ((aeval τ A : ℝ) : ℂ) := aeval_algebraMap_apply ℂ τ A
    rw [e1, e2, e3] at heval
    exact_mod_cast heval
  have hτm : τ ^ m ≠ 0 := pow_ne_zero _ hτ0
  rw [← hreal]
  field_simp

/-- **[P] Corollary 5.3 with the new exponents** (frozen statement `IntegralityNew c₃ c₁`), given the
even cap: `heven` is exactly the statement of `LucasB.Even.even_cap`, so `LucasB.Integrality` closes it
with `integralityNew LucasB.Even.even_cap`. -/
theorem integralityNew
    (heven : ∀ (K i d : ℕ), 2 ≤ d → d % 2 = 0 → d / 2 ≤ K → ∀ (ω : ℂ), IsPrimitiveRoot ω d →
      uniformizer ω ^ (3 * K) * (Delta 1 1 c₃ c₁ (RatFunc.X : RatFunc ℂ) K).coeff i ∈ regularAt ω) :
    IntegralityNew c₃ c₁ :=
  integralityNew_of_local_bounds c₃ c₁ (localBoundsNew c₃ c₁ heven)

end LucasB.Odd
