module

public import QChi3.Denom.Specialize
public import QZeta3.LocalPoleDescent
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

/-!
# From local cyclotomic pole bounds to `Integrality`

Adapted from uplift-universal's `QCatalan/DenominatorDescent.lean` (Apache-2.0).
Changes: the exponent `rawE K d` is replaced by the frozen `Ebar K M d`, the range
`d ≤ 4K` by `d ≤ 6K`, and the determinant is the generic χ₋₃ determinant with `M ≤ K` poles.
-/

open Polynomial Finset
open QZeta3.Generic (regularAt uniformizer integerMonicFractions intPolynomialMap localEval
  polynomial_mem_regularAt)

namespace QChi3.Denom

/-- The integer polynomial whose value at `b` is `CK b K M`. -/
noncomputable def cyclotomicClearing (K M : ℕ) : ℤ[X] :=
  ∏ d ∈ Icc 1 (6 * K), (cyclotomic d ℤ) ^ Ebar K M d

@[simp] theorem cyclotomicClearing_eval (b K M : ℕ) :
    (cyclotomicClearing K M).eval (b : ℤ) = CK b K M := by
  simp [cyclotomicClearing, CK, Phi, Polynomial.eval_prod]

variable {𝕜 : Type*} [Field 𝕜]

theorem cyclotomicClearing_map (K M : ℕ) :
    (cyclotomicClearing K M).map (Int.castRingHom 𝕜) =
      ∏ d ∈ Icc 1 (6 * K), (cyclotomic d 𝕜) ^ Ebar K M d := by
  simp [cyclotomicClearing, Polynomial.map_prod, Polynomial.map_cyclotomic]

theorem uniformizer_pow_dvd_cyclotomicClearing (K M d : ℕ) (hd : d ∈ Icc 1 (6 * K))
    (ω : 𝕜) (hω : IsPrimitiveRoot ω d) :
    (X - C ω) ^ Ebar K M d ∣ (cyclotomicClearing K M).map (Int.castRingHom 𝕜) := by
  rw [cyclotomicClearing_map]
  exact (pow_dvd_pow_of_dvd
    (Polynomial.dvd_iff_isRoot.mpr (hω.isRoot_cyclotomic (mem_Icc.mp hd).1)) _).trans
    (Finset.dvd_prod_of_mem (fun e => (cyclotomic e 𝕜) ^ Ebar K M e) hd)

variable [CharZero 𝕜]

/-- Local bounds at primitive roots suffice to clear every nonzero finite pole. -/
theorem cyclotomicClearing_mul_regular (K M i : ℕ) (hMK : M ≤ K)
    (hbound : ∀ d ∈ Icc 1 (6 * K), ∀ ω : 𝕜, IsPrimitiveRoot ω d →
      uniformizer ω ^ Ebar K M d * (Delta (RatFunc.X : RatFunc 𝕜) K M).coeff i ∈ regularAt ω)
    (ω : 𝕜) (hω : ω ≠ 0) :
    intPolynomialMap (𝕜 := 𝕜) (cyclotomicClearing K M) *
      (Delta (RatFunc.X : RatFunc 𝕜) K M).coeff i ∈ regularAt ω := by
  classical
  by_cases hroot : ∃ n ∈ Icc 1 (6 * K), ω ^ n = 1
  · obtain ⟨n, hn, hpow⟩ := hroot
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    have hdpos : 0 < orderOf ω := Nat.pos_of_dvd_of_pos hdvd (mem_Icc.mp hn).1
    have hd : orderOf ω ∈ Icc 1 (6 * K) :=
      mem_Icc.mpr ⟨hdpos, (Nat.le_of_dvd (mem_Icc.mp hn).1 hdvd).trans (mem_Icc.mp hn).2⟩
    obtain ⟨A, hA⟩ := uniformizer_pow_dvd_cyclotomicClearing K M (orderOf ω) hd ω
      (IsPrimitiveRoot.orderOf ω)
    have hr := (regularAt ω).mul_mem (polynomial_mem_regularAt ω A)
      (hbound (orderOf ω) hd ω (IsPrimitiveRoot.orderOf ω))
    convert hr using 1
    rw [QZeta3.Generic.intPolynomialMap_apply, hA, map_mul, map_pow]
    simp only [uniformizer]
    ring
  · exact (regularAt ω).mul_mem (polynomial_mem_regularAt ω _)
      (Delta_coeff_regular_of_not_root K M i hMK ω hω (by simpa using hroot))

theorem exists_integer_laurent_of_cyclotomic_bounds [IsAlgClosed 𝕜] (K M i : ℕ) (hMK : M ≤ K)
    (hbound : ∀ d ∈ Icc 1 (6 * K), ∀ ω : 𝕜, IsPrimitiveRoot ω d →
      uniformizer ω ^ Ebar K M d * (Delta (RatFunc.X : RatFunc 𝕜) K M).coeff i ∈ regularAt ω) :
    ∃ m : ℕ, ∃ A : ℤ[X],
      intPolynomialMap (𝕜 := 𝕜) (X ^ m) *
        (intPolynomialMap (cyclotomicClearing K M) *
          (Delta (RatFunc.X : RatFunc 𝕜) K M).coeff i) = intPolynomialMap A := by
  let x := intPolynomialMap (𝕜 := 𝕜) (cyclotomicClearing K M) *
    (Delta (RatFunc.X : RatFunc 𝕜) K M).coeff i
  have hx : x ∈ integerMonicFractions := integerMonicFractions.mul_mem
    (QZeta3.Generic.integerPolynomial_mem _) (Delta_coeff_integerMonicFraction K M i)
  obtain ⟨m, P, hP⟩ := QZeta3.Generic.exists_polynomial_multiple_of_regular_uniformizers x 1
    (fun ω hω => by
      have hmult : rootMultiplicity ω (1 : 𝕜[X]) = 0 := by
        simpa only [map_one] using rootMultiplicity_C (1 : 𝕜) ω
      simpa only [hmult, pow_zero, one_mul] using
        cyclotomicClearing_mul_regular K M i hMK hbound ω hω)
  have hP' : intPolynomialMap (𝕜 := 𝕜) (X ^ m) * x =
      algebraMap 𝕜[X] (RatFunc 𝕜) P := by
    simpa [intPolynomialMap] using hP
  obtain ⟨A, hA⟩ := QZeta3.Generic.laurent_of_integerMonicFraction x hx m P hP'
  exact ⟨m, A, hA⟩

omit [CharZero 𝕜] in
theorem eval_intPolynomialMap_natCast (A : ℤ[X]) (p : ℕ) :
    RatFunc.eval (RingHom.id 𝕜) (p : 𝕜) (intPolynomialMap A) =
      ((A.eval (p : ℤ) : ℤ) : 𝕜) := by
  change RatFunc.eval (RingHom.id 𝕜) (p : 𝕜)
    (algebraMap 𝕜[X] (RatFunc 𝕜) (A.map (Int.castRingHom 𝕜))) = _
  rw [RatFunc.eval_algebraMap]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Polynomial.eval₂_id, Polynomial.eval_map]
  have h := Polynomial.eval₂_at_apply (p := A) (Int.castRingHom 𝕜) (p : ℤ)
  simp only [Int.coe_castRingHom, Int.cast_natCast] at h
  exact h

theorem denominators_clear_of_integer_laurent {b : ℕ} (hb : 2 ≤ b) (K M i m : ℕ)
    (A : ℤ[X])
    (hA : intPolynomialMap (𝕜 := 𝕜) (X ^ m) *
      (intPolynomialMap (cyclotomicClearing K M) *
        (Delta (RatFunc.X : RatFunc 𝕜) K M).coeff i) = intPolynomialMap A) :
    (CK b K M : ℚ) * (QChi3.Delta b K M).coeff i * (b : ℚ) ^ m = ((A.eval (b : ℤ) : ℤ) : ℚ) := by
  let R := regularAt (b : 𝕜)
  let u : R := ⟨intPolynomialMap (𝕜 := 𝕜) (X ^ m), polynomial_mem_regularAt _ _⟩
  let v : R := ⟨intPolynomialMap (𝕜 := 𝕜) (cyclotomicClearing K M),
    polynomial_mem_regularAt _ _⟩
  let w : R := ⟨(Delta (RatFunc.X : RatFunc 𝕜) K M).coeff i,
    Delta_coeff_mem_regularAt_natCast hb K M i⟩
  let a : R := ⟨intPolynomialMap (𝕜 := 𝕜) A, polynomial_mem_regularAt _ _⟩
  have he : u * (v * w) = a := Subtype.ext hA
  have heval := congrArg (localEval (b : 𝕜)) he
  simp only [map_mul, QZeta3.Generic.localEval_apply] at heval
  change RatFunc.eval (RingHom.id 𝕜) (b : 𝕜) (intPolynomialMap (X ^ m)) *
    (RatFunc.eval (RingHom.id 𝕜) (b : 𝕜) (intPolynomialMap (cyclotomicClearing K M)) *
      RatFunc.eval (RingHom.id 𝕜) (b : 𝕜) ((Delta RatFunc.X K M).coeff i)) =
    RatFunc.eval (RingHom.id 𝕜) (b : 𝕜) (intPolynomialMap A) at heval
  rw [eval_intPolynomialMap_natCast, eval_intPolynomialMap_natCast,
    eval_intPolynomialMap_natCast, eval_Delta_coeff_natCast hb K M i,
    cyclotomicClearing_eval, Polynomial.eval_pow, Polynomial.eval_X] at heval
  apply Rat.cast_injective (α := 𝕜)
  push_cast
  simpa only [Int.cast_pow, Int.cast_natCast, mul_comm, mul_left_comm, mul_assoc] using heval

/-- The complete arithmetic descent, parameterised only by the local cyclotomic estimate. -/
theorem integrality_of_local_bounds [IsAlgClosed 𝕜] {b : ℕ} (hb : 2 ≤ b) (K M i : ℕ)
    (hMK : M ≤ K)
    (hbound : ∀ d ∈ Icc 1 (6 * K), ∀ ω : 𝕜, IsPrimitiveRoot ω d →
      uniformizer ω ^ Ebar K M d * (Delta (RatFunc.X : RatFunc 𝕜) K M).coeff i ∈ regularAt ω) :
    ∃ (m : ℕ) (z : ℤ), (CK b K M : ℚ) * (QChi3.Delta b K M).coeff i * (b : ℚ) ^ m = z := by
  obtain ⟨m, A, hA⟩ := exists_integer_laurent_of_cyclotomic_bounds K M i hMK hbound
  exact ⟨m, A.eval (b : ℤ), denominators_clear_of_integer_laurent hb K M i m A hA⟩

end QChi3.Denom
