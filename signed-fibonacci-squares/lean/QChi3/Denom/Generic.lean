module

public import QChi3.Defs
public import QZeta3.GenericGram

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

/-!
# Generic χ₋₃ moments over an arbitrary field

Adapted from uplift-universal's `QCatalan/CyclotomicAuxGeneric.lean` and
`QZeta3/GenericGram.lean` (Apache-2.0, see `NOTICE_UPLIFT.md`).
Changes: the character modulo four is replaced by `QChi3.chi`, the nodes `z^(2a)` by
`z^(3a)`, the moments by `ν_j = j z^j/(z^{2j}+z^j+1)`, the residue signs are dropped,
and the number `M` of poles is a separate parameter (the Hankel size is `K`).

Specialising `z = (b : ℚ)` gives the frozen objects of `QChi3.Defs` definitionally
(`Delta_natCast`).
-/

open Polynomial Finset

namespace QChi3.Denom

variable {𝕜 : Type*} [Field 𝕜]

def nu (z : 𝕜) (j : ℕ) : 𝕜 := (j : 𝕜) * z ^ j / (z ^ (2 * j) + z ^ j + 1)
def g2 (y : 𝕜) : 𝕜 := y / (1 - y) ^ 2
def S (z : 𝕜) (N : ℕ) : 𝕜 := ∑ n ∈ Icc 1 N, (chi n : 𝕜) * g2 (z ^ n)
noncomputable def F (z : 𝕜) (M : ℕ) : 𝕜[X] := ∏ a ∈ Icc 1 M, (X - C (z ^ (3 * a)))
noncomputable def Lpoly (z : 𝕜) (f : 𝕜[X]) : 𝕜 := ∑ j ∈ f.support, f.coeff j * nu z j
noncomputable def res (z : 𝕜) (M k a : ℕ) : 𝕜 :=
  z ^ (3 * a * k) / (derivative (F z M)).eval (z ^ (3 * a))
noncomputable def mConst (z : 𝕜) (M k : ℕ) : 𝕜 :=
  Lpoly z (X ^ k /ₘ F z M) + ∑ a ∈ Icc 1 M, res z M k a * S z (3 * a) / z ^ (3 * a)
noncomputable def mLin (z : 𝕜) (M k : ℕ) : 𝕜 := -∑ a ∈ Icc 1 M, res z M k a / z ^ (3 * a)
def nrm (z : 𝕜) (M : ℕ) : 𝕜 := (-1) ^ M * z ^ (3 * (M * (M + 1) / 2))
noncomputable def hankelLin (z : 𝕜) (K M : ℕ) : Matrix (Fin K) (Fin K) 𝕜 :=
  Matrix.of fun i j => nrm z M * mLin z M (i.val + j.val)
noncomputable def hankelConst (z : 𝕜) (K M : ℕ) : Matrix (Fin K) (Fin K) 𝕜 :=
  Matrix.of fun i j => nrm z M * mConst z M (i.val + j.val)
noncomputable def Delta (z : 𝕜) (K M : ℕ) : 𝕜[X] :=
  Matrix.det ((X : 𝕜[X]) • (hankelLin z K M).map C + (hankelConst z K M).map C)

theorem g2_eq (y : 𝕜) : g2 y = y * ((y - 1)⁻¹) ^ 2 := by
  rw [g2, div_eq_mul_inv, inv_pow, show (1 - y) ^ 2 = (y - 1) ^ 2 by ring]

/-- Specialisation at a natural base is exactly the frozen determinant. -/
theorem Delta_natCast (b K M : ℕ) : Delta (b : ℚ) K M = QChi3.Delta b K M := rfl

theorem F_eq_cube_base (z : 𝕜) (M : ℕ) : F z M = QZeta3.Generic.F (z ^ 3) M := by
  simp [F, QZeta3.Generic.F, pow_mul]

theorem F_monic (z : 𝕜) (M : ℕ) : (F z M).Monic := by
  rw [F_eq_cube_base]; exact QZeta3.Generic.F_monic _ _

theorem F_natDegree (z : 𝕜) (M : ℕ) : (F z M).natDegree = M := by
  rw [F_eq_cube_base]; exact QZeta3.Generic.F_natDegree _ _

theorem derivative_F_eval_eq_prod (z : 𝕜) (M a : ℕ) (ha : a ∈ Icc 1 M) :
    (derivative (F z M)).eval (z ^ (3 * a)) =
      ∏ b ∈ (Icc 1 M).erase a, (z ^ (3 * a) - z ^ (3 * b)) := by
  rw [F_eq_cube_base, pow_mul, QZeta3.Generic.derivative_F_eval_eq_prod _ M a ha]
  simp only [pow_mul]

theorem quotient_coeff_mem_subring (R : Subring 𝕜) (z : 𝕜) (hz : z ∈ R) (M : ℕ)
    (f : 𝕜[X]) (hf : ∀ i, f.coeff i ∈ R) (i : ℕ) : (f /ₘ F z M).coeff i ∈ R := by
  rw [F_eq_cube_base]
  exact QZeta3.Generic.quotient_coeff_mem_subring R (z ^ 3) (R.pow_mem hz 3) M f hf i

theorem remainder_coeff_mem_subring (R : Subring 𝕜) (z : 𝕜) (hz : z ∈ R) (M : ℕ)
    (f : 𝕜[X]) (hf : ∀ i, f.coeff i ∈ R) (i : ℕ) : (f %ₘ F z M).coeff i ∈ R := by
  have hdec : f %ₘ F z M = f - F z M * (f /ₘ F z M) :=
    Polynomial.modByMonic_eq_sub_mul_div f (F z M)
  rw [hdec, Polynomial.coeff_sub]
  refine R.sub_mem (hf i) ?_
  have hF : ∀ j, (F z M).coeff j ∈ R := by
    intro j
    let P : R[X] := ∏ a ∈ Icc 1 M, (X - C ((⟨z, hz⟩ : R) ^ (3 * a)))
    have hmap : P.map R.subtype = F z M := by simp [P, F, Polynomial.map_prod]
    rw [← hmap, Polynomial.coeff_map]
    exact (P.coeff j).property
  have hq := quotient_coeff_mem_subring R z hz M f hf
  have := (QZeta3.Generic.coeff_mem_iff_lifts R _).mpr
    ((Polynomial.liftsRing R.subtype).mul_mem ((QZeta3.Generic.coeff_mem_iff_lifts R _).mp hF)
      ((QZeta3.Generic.coeff_mem_iff_lifts R _).mp hq))
  exact this i

noncomputable def LpolyLinear (z : 𝕜) : 𝕜[X] →ₗ[𝕜] 𝕜 :=
  Polynomial.lsum (fun j => LinearMap.mulRight 𝕜 (nu z j))

@[simp] theorem LpolyLinear_apply (z : 𝕜) (f : 𝕜[X]) : LpolyLinear z f = Lpoly z f := rfl

theorem Lpoly_add (z : 𝕜) (f g : 𝕜[X]) : Lpoly z (f + g) = Lpoly z f + Lpoly z g :=
  (LpolyLinear z).map_add f g

theorem Lpoly_smul (z c : 𝕜) (f : 𝕜[X]) : Lpoly z (c • f) = c * Lpoly z f :=
  (LpolyLinear z).map_smul c f

/-- The functional `f ↦ L_X(f/F)`, written with polynomial quotient and residues. -/
noncomputable def momentPolynomial (z : 𝕜) (M : ℕ) (f : 𝕜[X]) : 𝕜[X] :=
  C (Lpoly z (f /ₘ F z M)) - ∑ a ∈ Icc 1 M,
    C (f.eval (z ^ (3 * a)) / (z ^ (3 * a) * (derivative (F z M)).eval (z ^ (3 * a)))) *
      (X - C (S z (3 * a)))

noncomputable def momentFunctional (z : 𝕜) (M : ℕ) : 𝕜[X] →ₗ[𝕜] 𝕜[X] where
  toFun := momentPolynomial z M
  map_add' f g := by
    simp only [momentPolynomial, Polynomial.add_divByMonic, Lpoly_add, map_add,
      Polynomial.eval_add, add_div, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    simp only [momentPolynomial, Polynomial.smul_divByMonic, Lpoly_smul,
      Polynomial.eval_smul, smul_eq_mul, mul_div_assoc, map_mul, RingHom.id_apply]
    rw [Polynomial.smul_eq_C_mul, mul_sub, Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro a _
    ring

@[simp] theorem momentFunctional_apply (z : 𝕜) (M : ℕ) (f : 𝕜[X]) :
    momentFunctional z M f = momentPolynomial z M f := rfl

theorem momentPolynomial_monomial (z : 𝕜) (M n : ℕ) :
    momentPolynomial z M (X ^ n) = X * C (mLin z M n) + C (mConst z M n) := by
  have he (a : ℕ) : (X ^ n : 𝕜[X]).eval (z ^ (3 * a)) /
      (z ^ (3 * a) * (derivative (F z M)).eval (z ^ (3 * a))) = res z M n a / z ^ (3 * a) := by
    simp only [Polynomial.eval_pow, Polynomial.eval_X, res, ← pow_mul]
    ring
  simp only [momentPolynomial, he, mLin, mConst, map_neg, map_add, map_sum]
  rw [mul_neg, Finset.mul_sum]
  have hsum : (∑ a ∈ Icc 1 M, C (res z M n a / z ^ (3 * a)) * (X - C (S z (3 * a)))) =
      (∑ a ∈ Icc 1 M, X * C (res z M n a / z ^ (3 * a))) -
        ∑ a ∈ Icc 1 M, C (res z M n a * S z (3 * a) / z ^ (3 * a)) := by
    rw [← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    rw [mul_sub, ← map_mul]
    congr 1
    · ring
    · congr 1
      ring
  rw [hsum]
  ring

noncomputable def normalizedGram (z : 𝕜) (K M : ℕ) (G : Fin K → 𝕜[X]) :
    Matrix (Fin K) (Fin K) 𝕜[X] :=
  Matrix.of fun i j => C (nrm z M) * momentPolynomial z M (G i * G j)

noncomputable def unnormalizedGram (z : 𝕜) (K M : ℕ) (G : Fin K → 𝕜[X]) :
    Matrix (Fin K) (Fin K) 𝕜[X] :=
  Matrix.of fun i j => momentPolynomial z M (G i * G j)

noncomputable def polynomialChange (K : ℕ) (G : Fin K → 𝕜[X]) : Matrix (Fin K) (Fin K) 𝕜 :=
  Matrix.of fun i j => (G i).coeff j.val

theorem normalizedGram_congruence (z : 𝕜) (K M : ℕ) (G : Fin K → 𝕜[X])
    (hG : ∀ i, (G i).natDegree < K) :
    normalizedGram z K M G = (polynomialChange K G).map C *
      ((X : 𝕜[X]) • (hankelLin z K M).map C + (hankelConst z K M).map C) *
      ((polynomialChange K G).map C).transpose := by
  let U := polynomialChange K G
  let L : 𝕜[X] →ₗ[𝕜] 𝕜[X] := (nrm z M) • momentFunctional z M
  have hexp (i : Fin K) : G i = ∑ j : Fin K, U i j • (X : 𝕜[X]) ^ j.val := by
    have h := (G i).as_sum_range_C_mul_X_pow' (hG i)
    rw [← Fin.sum_univ_eq_sum_range _ K] at h
    simpa only [U, polynomialChange, Matrix.of_apply, Polynomial.smul_eq_C_mul] using h
  have hmono (i j : Fin K) :
      L ((X : 𝕜[X]) ^ (i.val + j.val)) =
        ((X : 𝕜[X]) • (hankelLin z K M).map C + (hankelConst z K M).map C) i j := by
    simp only [L, LinearMap.smul_apply, momentFunctional_apply, momentPolynomial_monomial,
      Polynomial.smul_eq_C_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      hankelLin, hankelConst, Matrix.of_apply, smul_eq_mul, map_mul]
    ring
  apply Matrix.ext
  intro i j
  have hid : normalizedGram z K M G i j = L (G i * G j) := by
    simp [normalizedGram, L, Polynomial.smul_eq_C_mul]
  rw [hid, hexp i, hexp j]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← pow_add, map_sum, map_smul, hmono]
  simp only [Polynomial.smul_eq_C_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul,
    Finset.mul_sum]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro r _
  ring

theorem det_normalizedGram (z : 𝕜) (K M : ℕ) (G : Fin K → 𝕜[X])
    (hG : ∀ i, (G i).natDegree < K) :
    (normalizedGram z K M G).det = C ((polynomialChange K G).det) ^ 2 * Delta z K M := by
  rw [normalizedGram_congruence z K M G hG, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  have hm : ((polynomialChange K G).map C).det = C ((polynomialChange K G).det) :=
    (RingHom.map_det C (polynomialChange K G)).symm
  rw [hm]
  unfold Delta
  ring

theorem det_normalizedGram_eq_unnormalized (z : 𝕜) (K M : ℕ) (G : Fin K → 𝕜[X]) :
    (normalizedGram z K M G).det = C (nrm z M) ^ K * (unnormalizedGram z K M G).det := by
  have hmatrix : normalizedGram z K M G = C (nrm z M) • unnormalizedGram z K M G := by
    ext a b
    rfl
  rw [hmatrix, Matrix.det_smul, Fintype.card_fin]

end QChi3.Denom
