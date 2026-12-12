module

public import QChi3.Denom.Generic
public import QZeta3.GenericSpecialization
public import QZeta3.IntegerFractions
public import QZeta3.LocalEvaluation

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

/-!
# Localisation, specialisation and integer fractions for the generic χ₋₃ determinant

Adapted from uplift-universal's `QZeta3/GenericMoments.lean` (`LocalizationData`),
`QZeta3/GenericSpecialization.lean`, `QCatalan/GenericSpecialization.lean`,
`QCatalan/GenericEvaluation.lean` and `QCatalan/IntegerFractions.lean` (Apache-2.0).
Changes: the denominators are `z^n − 1` (`n ≤ 3M`) and `z^{2j}+z^j+1` (`j ≤ 2K`);
nodes `z^(3a)`; `M` poles in a Hankel matrix of size `K`.
-/

open Polynomial Finset
open QZeta3.Generic (regularAt uniformizer integerMonicFractions intPolynomialMap)

namespace QChi3.Denom

variable {𝕜 𝕝 : Type*} [Field 𝕜] [Field 𝕝]

/-- The denominators needed by the construction. -/
structure LocData (R : Subring 𝕜) (z : 𝕜) (K M : ℕ) : Prop where
  base_mem : z ∈ R
  inv_base_mem : z⁻¹ ∈ R
  inv_geom_mem : ∀ n ∈ Icc 1 (3 * M), (z ^ n - 1)⁻¹ ∈ R
  inv_trin_mem : ∀ j ∈ Icc 1 (2 * K), (z ^ (2 * j) + z ^ j + 1)⁻¹ ∈ R

namespace LocData
variable {R : Subring 𝕜} {z : 𝕜} {K M : ℕ} (h : LocData R z K M)
include h

theorem cube : QZeta3.Generic.LocalizationData R (z ^ 3) M where
  base_mem := R.pow_mem h.base_mem 3
  inv_base_mem := by simpa only [← inv_pow] using R.pow_mem h.inv_base_mem 3
  inv_geom_mem n hn := by
    have hb := h.inv_geom_mem (3 * n) (mem_Icc.mpr ⟨by have := (mem_Icc.mp hn).1; omega,
      by have := (mem_Icc.mp hn).2; omega⟩)
    simpa only [pow_mul] using hb

theorem inverse_derivative_mem (a : ℕ) (ha : a ∈ Icc 1 M) :
    ((derivative (F z M)).eval (z ^ (3 * a)))⁻¹ ∈ R := by
  simpa only [F_eq_cube_base, pow_mul] using h.cube.inverse_derivative_mem a ha

theorem res_mem (k a : ℕ) (ha : a ∈ Icc 1 M) : res z M k a ∈ R := by
  rw [res, div_eq_mul_inv]
  exact R.mul_mem (R.pow_mem h.base_mem _) (h.inverse_derivative_mem a ha)

theorem S_mem (N : ℕ) (hN : N ≤ 3 * M) : S z N ∈ R := by
  unfold S
  apply R.sum_mem
  intro n hn
  rw [g2_eq]
  exact R.mul_mem (intCast_mem R _) (R.mul_mem (R.pow_mem h.base_mem _)
    (R.pow_mem (h.inv_geom_mem n (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,
      (mem_Icc.mp hn).2.trans hN⟩)) 2))

theorem nu_mem (j : ℕ) (hj : j ≤ 2 * K) : nu z j ∈ R := by
  unfold nu
  by_cases hj0 : j = 0
  · subst j; simp
  · rw [div_eq_mul_inv]
    exact R.mul_mem (R.mul_mem (natCast_mem R j) (R.pow_mem h.base_mem j))
      (h.inv_trin_mem j (mem_Icc.mpr ⟨by omega, hj⟩))

theorem Lpoly_mem (f : 𝕜[X]) (hf : ∀ i, f.coeff i ∈ R) (hdeg : f.natDegree ≤ 2 * K) :
    Lpoly z f ∈ R := by
  unfold Lpoly
  apply R.sum_mem
  intro i hi
  exact R.mul_mem (hf i) (h.nu_mem i
    ((Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans hdeg))

theorem quotient_moment_mem (k : ℕ) (hk : k ≤ 2 * K) : Lpoly z (X ^ k /ₘ F z M) ∈ R := by
  apply h.Lpoly_mem _ (quotient_coeff_mem_subring R z h.base_mem M _ (fun i => by
    rw [Polynomial.coeff_X_pow]; split_ifs
    · exact R.one_mem
    · exact R.zero_mem))
  rw [Polynomial.natDegree_divByMonic _ (F_monic z M), Polynomial.natDegree_X_pow, F_natDegree]
  omega

theorem mConst_mem (k : ℕ) (hk : k ≤ 2 * K) : mConst z M k ∈ R := by
  unfold mConst
  apply R.add_mem (h.quotient_moment_mem k hk)
  apply R.sum_mem
  intro a ha
  rw [div_eq_mul_inv, ← inv_pow]
  exact R.mul_mem (R.mul_mem (h.res_mem k a ha) (h.S_mem (3 * a) (by
    have := (mem_Icc.mp ha).2; omega))) (R.pow_mem h.inv_base_mem _)

theorem mLin_mem (k : ℕ) : mLin z M k ∈ R := by
  unfold mLin
  apply R.neg_mem
  apply R.sum_mem
  intro a ha
  rw [div_eq_mul_inv, ← inv_pow]
  exact R.mul_mem (h.res_mem k a ha) (R.pow_mem h.inv_base_mem _)

theorem nrm_mem : nrm z M ∈ R :=
  R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) M) (R.pow_mem h.base_mem _)

theorem Delta_coeff_mem (i : ℕ) : (Delta z K M).coeff i ∈ R := by
  unfold Delta
  apply QZeta3.Generic.det_coeff_mem R
  intro a b j
  let T := Polynomial.liftsRing R.subtype
  have hC (x : 𝕜) (hx : x ∈ R) : C x ∈ T :=
    (Polynomial.lifts_iff_liftsRing _ _).mp (Polynomial.C'_mem_lifts ⟨⟨x, hx⟩, rfl⟩)
  have hX : (X : 𝕜[X]) ∈ T :=
    (Polynomial.lifts_iff_liftsRing _ _).mp (Polynomial.X_mem_lifts R.subtype)
  have hp := T.add_mem (T.mul_mem hX
      (hC (nrm z M * mLin z M (a.val + b.val)) (R.mul_mem h.nrm_mem (h.mLin_mem _))))
    (hC (nrm z M * mConst z M (a.val + b.val))
      (R.mul_mem h.nrm_mem (h.mConst_mem _ (by have := a.isLt; have := b.isLt; omega))))
  have hp' : ((X : 𝕜[X]) • (hankelLin z K M).map C + (hankelConst z K M).map C) a b ∈ T := by
    simpa [hankelLin, hankelConst, Polynomial.smul_eq_C_mul] using hp
  exact (QZeta3.Generic.coeff_mem_iff_lifts R _).mpr hp' j

end LocData

namespace Spec
open QZeta3.Generic.Specialization
variable {R : Subring 𝕜} {φ : R →+* 𝕝} {z : 𝕜} {w : 𝕝} {K M : ℕ}

theorem maps_intCast (n : ℤ) : Maps φ (n : 𝕜) (n : 𝕝) :=
  ⟨(n : R), by simp, by simp⟩

theorem maps_F (hz : Maps φ z w) (M : ℕ) : MapsPolynomial φ (F z M) (F w M) := by
  apply MapsPolynomial.prod
  intro a _
  exact MapsPolynomial.X.sub (MapsPolynomial.C (hz.pow (3 * a)))

theorem maps_res (h : LocData R z K M) (hz : Maps φ z w) (k a : ℕ)
    (ha : a ∈ Icc 1 M) : Maps φ (res z M k a) (res w M k a) := by
  unfold res
  simp only [div_eq_mul_inv]
  exact (hz.pow _).mul (((maps_F hz M).derivative.eval (hz.pow (3 * a))).inv
    (h.inverse_derivative_mem a ha))

theorem maps_S (h : LocData R z K M) (hz : Maps φ z w) (N : ℕ) (hN : N ≤ 3 * M) :
    Maps φ (S z N) (S w N) := by
  apply Maps.sum
  intro n hn
  rw [g2_eq, g2_eq]
  exact (maps_intCast _).mul ((hz.pow n).mul ((((hz.pow n).sub Maps.one).inv
    (h.inv_geom_mem n (mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans hN⟩))).pow 2))

theorem maps_nu (h : LocData R z K M) (hz : Maps φ z w) (j : ℕ) (hj : j ≤ 2 * K) :
    Maps φ (nu z j) (nu w j) := by
  by_cases hzero : j = 0
  · subst j
    simpa [nu] using (Maps.zero (φ := φ))
  · simp only [nu, div_eq_mul_inv]
    exact ((Maps.natCast j).mul (hz.pow j)).mul
      ((((hz.pow (2 * j)).add (hz.pow j)).add Maps.one).inv
        (h.inv_trin_mem j (mem_Icc.mpr ⟨by omega, hj⟩)))

theorem maps_mLin (h : LocData R z K M) (hz : Maps φ z w) (k : ℕ) :
    Maps φ (mLin z M k) (mLin w M k) := by
  apply Maps.neg
  apply Maps.sum
  intro a ha
  simp only [div_eq_mul_inv, ← inv_pow]
  exact (maps_res h hz k a ha).mul ((hz.inv h.inv_base_mem).pow (3 * a))

theorem Lpoly_eq_sum_range (z : 𝕜) (f : 𝕜[X]) (n : ℕ) (hn : f.natDegree < n) :
    Lpoly z f = ∑ j ∈ range n, f.coeff j * nu z j := by
  change f.sum (fun j c => c * nu z j) = _
  exact f.sum_over_range' (f := fun j c => c * nu z j) (fun j => zero_mul (nu z j)) n hn

theorem maps_quotient_moment (h : LocData R z K M) (hz : Maps φ z w)
    (k : ℕ) (hk : k ≤ 2 * K) :
    Maps φ (Lpoly z (X ^ k /ₘ F z M)) (Lpoly w (X ^ k /ₘ F w M)) := by
  have hd (v : 𝕜) : (X ^ k /ₘ F v M).natDegree < 2 * K + 1 := by
    rw [Polynomial.natDegree_divByMonic _ (F_monic v M), Polynomial.natDegree_X_pow,
      F_natDegree]
    omega
  have hw : (X ^ k /ₘ F w M).natDegree < 2 * K + 1 := by
    rw [Polynomial.natDegree_divByMonic _ (F_monic w M), Polynomial.natDegree_X_pow,
      F_natDegree]
    omega
  rw [Lpoly_eq_sum_range z _ (2 * K + 1) (hd z), Lpoly_eq_sum_range w _ (2 * K + 1) hw]
  apply Maps.sum
  intro j hj
  exact (((MapsPolynomial.X.pow k).divByMonic (maps_F hz M) (F_monic z M)).coeff j).mul
    (maps_nu h hz j (by have := mem_range.mp hj; omega))

theorem maps_mConst (h : LocData R z K M) (hz : Maps φ z w)
    (k : ℕ) (hk : k ≤ 2 * K) : Maps φ (mConst z M k) (mConst w M k) := by
  apply Maps.add (maps_quotient_moment h hz k hk)
  apply Maps.sum
  intro a ha
  simp only [div_eq_mul_inv, ← inv_pow]
  exact ((maps_res h hz k a ha).mul (maps_S h hz (3 * a)
    (by have := (mem_Icc.mp ha).2; omega))).mul ((hz.inv h.inv_base_mem).pow (3 * a))

theorem maps_nrm (hz : Maps φ z w) (M : ℕ) : Maps φ (nrm z M) (nrm w M) :=
  ((Maps.one.neg).pow M).mul (hz.pow _)

theorem maps_Delta (h : LocData R z K M) (hz : Maps φ z w) :
    MapsPolynomial φ (Delta z K M) (Delta w K M) := by
  apply MapsPolynomial.det
  intro i j
  have := (MapsPolynomial.X.mul (MapsPolynomial.C
    ((maps_nrm hz M).mul (maps_mLin h hz (i.val + j.val))))).add
    (MapsPolynomial.C ((maps_nrm hz M).mul (maps_mConst h hz (i.val + j.val)
      (by have := i.isLt; have := j.isLt; omega))))
  simpa [hankelLin, hankelConst, Polynomial.smul_eq_C_mul] using this

theorem specialize_Delta_coeff (h : LocData R z K M) (φ : R →+* 𝕝) (i : ℕ) :
    φ ⟨(Delta z K M).coeff i, h.Delta_coeff_mem i⟩ =
      (Delta (φ ⟨z, h.base_mem⟩) K M).coeff i :=
  ((maps_Delta h (Maps.of_mem h.base_mem)).coeff i).value (h.Delta_coeff_mem i)

theorem map_Delta (f : 𝕜 →+* 𝕝) (z : 𝕜) (K M : ℕ) :
    (Delta z K M).map f = Delta (f z) K M := by
  let h : LocData (⊤ : Subring 𝕜) z K M :=
    ⟨by trivial, by trivial, by intros; trivial, by intros; trivial⟩
  ext i
  simpa using specialize_Delta_coeff h (f.comp (⊤ : Subring 𝕜).subtype) i

end Spec

/-! ### Evaluation at a natural base -/

section Eval
open QZeta3.Generic
variable [CharZero 𝕜]

theorem natCast_pow_ne_one {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) : (b : 𝕜) ^ n ≠ 1 := by
  have hpn : 1 < b ^ n := Nat.one_lt_pow (by omega : n ≠ 0) (by omega : 1 < b)
  intro h
  have he : b ^ n = 1 := by exact_mod_cast h
  omega

theorem trin_mem_regularAt (ω : 𝕜) (j : ℕ) (hj : ω ^ (2 * j) + ω ^ j + 1 ≠ 0) :
    ((RatFunc.X : RatFunc 𝕜) ^ (2 * j) + RatFunc.X ^ j + 1)⁻¹ ∈ regularAt ω := by
  have h := inv_polynomial_mem_regularAt ω (X ^ (2 * j) + X ^ j + 1) (by simpa using hj)
  simpa using h

theorem locData_natCast {b : ℕ} (hb : 2 ≤ b) (K M : ℕ) :
    LocData (regularAt (b : 𝕜)) (RatFunc.X : RatFunc 𝕜) K M := by
  refine ⟨base_mem_regularAt _, inv_base_mem_regularAt _ ?_, ?_, ?_⟩
  · exact_mod_cast (show b ≠ 0 by omega)
  · intro n hn
    exact inv_geometric_mem_regularAt _ n (natCast_pow_ne_one hb (mem_Icc.mp hn).1)
  · intro j _
    apply trin_mem_regularAt
    exact_mod_cast (show b ^ (2 * j) + b ^ j + 1 ≠ 0 by omega)

theorem Delta_coeff_mem_regularAt_natCast {b : ℕ} (hb : 2 ≤ b) (K M i : ℕ) :
    (Delta (RatFunc.X : RatFunc 𝕜) K M).coeff i ∈ regularAt (b : 𝕜) :=
  (locData_natCast hb K M).Delta_coeff_mem i

/-- Generic specialisation recovers the frozen rational determinant coefficients. -/
theorem eval_Delta_coeff_natCast {b : ℕ} (hb : 2 ≤ b) (K M i : ℕ) :
    RatFunc.eval (RingHom.id 𝕜) (b : 𝕜) ((Delta (RatFunc.X : RatFunc 𝕜) K M).coeff i) =
      ((QChi3.Delta b K M).coeff i : 𝕜) := by
  have he := Spec.specialize_Delta_coeff (locData_natCast (𝕜 := 𝕜) hb K M) (localEval (b : 𝕜)) i
  simp only [localEval_apply, RatFunc.eval_X] at he
  rw [he]
  have hm := congrArg (fun f : 𝕜[X] => f.coeff i) (Spec.map_Delta (Rat.castHom 𝕜) (b : ℚ) K M)
  simpa only [Polynomial.coeff_map, Rat.coe_castHom, Rat.cast_natCast, Delta_natCast] using hm.symm

/-- Away from zero and the roots of unity of order at most `6K`, every coefficient is regular. -/
theorem Delta_coeff_regular_of_not_root (K M i : ℕ) (hMK : M ≤ K) (ω : 𝕜) (hω : ω ≠ 0)
    (hgeom : ∀ n ∈ Icc 1 (6 * K), ω ^ n ≠ 1) :
    (Delta (RatFunc.X : RatFunc 𝕜) K M).coeff i ∈ regularAt ω := by
  apply LocData.Delta_coeff_mem (K := K)
  refine ⟨base_mem_regularAt ω, inv_base_mem_regularAt ω hω, fun n hn =>
    inv_geometric_mem_regularAt ω n (hgeom n (mem_Icc.mpr ⟨(mem_Icc.mp hn).1, by
      have := (mem_Icc.mp hn).2; omega⟩)), ?_⟩
  intro j hj
  apply trin_mem_regularAt
  intro htrin
  have hj1 := (mem_Icc.mp hj).1
  have hjK := (mem_Icc.mp hj).2
  apply hgeom (3 * j) (mem_Icc.mpr ⟨by omega, by omega⟩)
  have he : ω ^ (3 * j) - 1 = (ω ^ j - 1) * (ω ^ (2 * j) + ω ^ j + 1) := by ring
  rw [htrin, mul_zero] at he
  exact sub_eq_zero.mp he

end Eval

/-! ### Integer fractions with monic denominators -/

theorem locData_integerMonicFractions (K M : ℕ) :
    LocData (integerMonicFractions (𝕜 := 𝕜)) RatFunc.X K M where
  base_mem := by
    simpa [intPolynomialMap] using QZeta3.Generic.integerPolynomial_mem (𝕜 := 𝕜) X
  inv_base_mem := by
    simpa [intPolynomialMap] using QZeta3.Generic.inverse_monic_mem (𝕜 := 𝕜) X monic_X
  inv_geom_mem n hn := by
    have hmonic : (X ^ n - 1 : ℤ[X]).Monic :=
      Polynomial.monic_X_pow_sub_C 1 (Nat.ne_zero_of_lt (Finset.mem_Icc.mp hn).1)
    have h := QZeta3.Generic.inverse_monic_mem (𝕜 := 𝕜) (X ^ n - 1) hmonic
    simpa [intPolynomialMap] using h
  inv_trin_mem j hj := by
    have hj1 := (mem_Icc.mp hj).1
    have hmonic : (X ^ (2 * j) + (X ^ j + 1) : ℤ[X]).Monic := by
      apply Polynomial.monic_X_pow_add
      calc (X ^ j + 1 : ℤ[X]).degree ≤ j := by
            have h1 : (X ^ j + 1 : ℤ[X]).degree ≤ max (X ^ j : ℤ[X]).degree (1 : ℤ[X]).degree :=
              Polynomial.degree_add_le _ _
            refine h1.trans (max_le ?_ ?_)
            · exact Polynomial.degree_X_pow_le j
            · rw [Polynomial.degree_one]; exact_mod_cast Nat.zero_le j
        _ < (2 * j : ℕ) := by exact_mod_cast (show j < 2 * j by omega)
    have h := QZeta3.Generic.inverse_monic_mem (𝕜 := 𝕜) (X ^ (2 * j) + (X ^ j + 1)) hmonic
    simpa [intPolynomialMap, add_assoc] using h

theorem Delta_coeff_integerMonicFraction (K M i : ℕ) :
    (Delta (RatFunc.X : RatFunc 𝕜) K M).coeff i ∈ integerMonicFractions :=
  (locData_integerMonicFractions (𝕜 := 𝕜) K M).Delta_coeff_mem i

end QChi3.Denom
