module

public import QChi3.Denom.Generic
public import QChi3.Denom.Clusters
public import QZeta3.MovingClusterBasis

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

/-!
# The cluster-adapted basis at a root of unity

For a cluster `I_c = {node e c i : i < m_c}` the basis polynomials are
`N_{c,j} = (F/F_c)·∏_{m_c−j ≤ i < m_c}(s − r_{node e c i})` (`j < m_c`), together with
`s^i F` (`i < K − M`), as in [P] §5 and the paper `s6_cyclo.tex`, Lemma `lem:basis`.
Adapted from uplift-universal's `QZeta3/ClusterBasis.lean`, `QZeta3/MovingClusterBasis.lean`,
`QZeta3/LocalClusterTransport.lean` and `QZeta3/LocalGramBounds.lean` (Apache-2.0).
Changes: the basis vanishes at the top nodes of its own cluster (not at a fixed centre),
clusters may be empty, extra rows `s^iF` are added, and the nodes are `z^(3a)`.
-/

open Polynomial Finset
open QZeta3.Generic (regularAt uniformizer localEval localBase localEval_localBase)

namespace QChi3.Denom

section Basis
variable {k : Type*} [CommRing k]

noncomputable def clusterProd (t : k) (M e c : ℕ) : k[X] :=
  ∏ i ∈ range (csize M e c), (X - C (t ^ (3 * node e c i)))

noncomputable def cplx (t : k) (M e : ℕ) (c : Fin e) : k[X] :=
  ∏ c' ∈ univ.erase c, clusterProd t M e c'

noncomputable def topf (t : k) (M e c j : ℕ) : k[X] :=
  ∏ i ∈ Ico (csize M e c - j) (csize M e c), (X - C (t ^ (3 * node e c i)))

noncomputable def Fp (t : k) (M e : ℕ) : k[X] := ∏ c : Fin e, clusterProd t M e c

abbrev CIdx (M e : ℕ) := Σ c : Fin e, Fin (csize M e c)
abbrev BIdx (K M e : ℕ) := CIdx M e ⊕ Fin (K - M)

noncomputable def bas (t : k) (K M e : ℕ) : BIdx K M e → k[X]
  | Sum.inl x => cplx t M e x.1 * topf t M e x.1 x.2
  | Sum.inr i => X ^ i.val * Fp t M e

theorem map_bas {k' : Type*} [CommRing k'] (f : k →+* k') (t : k) (K M e : ℕ)
    (x : BIdx K M e) : (bas t K M e x).map f = bas (f t) K M e x := by
  rcases x with x | i
  · simp [bas, cplx, topf, clusterProd, Polynomial.map_prod]
  · simp [bas, Fp, clusterProd, Polynomial.map_prod]

theorem clusterProd_monic (t : k) (M e c : ℕ) : (clusterProd t M e c).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem cplx_monic (t : k) (M e : ℕ) (c : Fin e) : (cplx t M e c).Monic :=
  monic_prod_of_monic _ _ fun _ _ => clusterProd_monic _ _ _ _

theorem topf_monic (t : k) (M e c j : ℕ) : (topf t M e c j).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem Fp_monic (t : k) (M e : ℕ) : (Fp t M e).Monic :=
  monic_prod_of_monic _ _ fun _ _ => clusterProd_monic _ _ _ _

variable [Nontrivial k]

theorem clusterProd_natDegree (t : k) (M e c : ℕ) :
    (clusterProd t M e c).natDegree = csize M e c := by
  unfold clusterProd
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]

theorem Fp_natDegree (t : k) {M e : ℕ} (he : 0 < e) : (Fp t M e).natDegree = M := by
  unfold Fp
  rw [natDegree_prod_of_monic _ _ fun _ _ => clusterProd_monic _ _ _ _]
  simp only [clusterProd_natDegree]
  exact sum_csize he

theorem cplx_natDegree (t : k) {M e : ℕ} (he : 0 < e) (c : Fin e) :
    (cplx t M e c).natDegree = M - csize M e c := by
  unfold cplx
  rw [natDegree_prod_of_monic _ _ fun _ _ => clusterProd_monic _ _ _ _]
  simp only [clusterProd_natDegree]
  have h := Finset.sum_erase_add univ (fun c' : Fin e => csize M e c') (mem_univ c)
  rw [sum_csize he] at h
  omega

theorem topf_natDegree (t : k) {M e c j : ℕ} (hj : j ≤ csize M e c) :
    (topf t M e c j).natDegree = j := by
  unfold topf
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  omega

theorem bas_natDegree_lt (t : k) {K M e : ℕ} (he : 0 < e) (hMK : M ≤ K)
    (x : BIdx K M e) : (bas t K M e x).natDegree < K := by
  rcases x with ⟨c, j⟩ | i
  · simp only [bas]
    rw [(cplx_monic t M e c).natDegree_mul (topf_monic t M e c j),
      cplx_natDegree t he, topf_natDegree t j.isLt.le]
    have := j.isLt
    have := (Nat.le_of_lt_succ (Nat.lt_succ_of_le (show csize M e c ≤ M from by
      have h := Finset.single_le_sum (f := fun c' : Fin e => csize M e c')
        (fun _ _ => Nat.zero_le _) (mem_univ c)
      rw [sum_csize he] at h
      exact h)))
    omega
  · simp only [bas]
    rw [(monic_X_pow i.val).natDegree_mul (Fp_monic t M e), natDegree_X_pow,
      Fp_natDegree t he]
    have := i.isLt
    omega

end Basis

theorem F_eq_Fp {𝕜 : Type*} [Field 𝕜] (z : 𝕜) {M e : ℕ} (he : 0 < e) : F z M = Fp z M e := by
  unfold F Fp clusterProd
  exact prod_Icc_eq_prod_clusters he _

theorem card_BIdx {K M e : ℕ} (he : 0 < e) (hMK : M ≤ K) : Fintype.card (BIdx K M e) = K := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  rw [sum_csize he]
  omega

/-! ### Reduction at a root of unity and invertibility -/

section Reduction
variable {𝕜 : Type*} [Field 𝕜]

theorem clusterProd_root {ω : 𝕜} {e : ℕ} (hη : (ω ^ 3) ^ e = 1) (M c : ℕ) :
    clusterProd ω M e c = (X - C ((ω ^ 3) ^ (c + 1))) ^ csize M e c := by
  unfold clusterProd
  rw [← card_range (csize M e c), ← prod_const]
  apply prod_congr (by simp)
  intro i _
  rw [pow_mul, node, pow_add, pow_mul, hη, one_pow, mul_one]

theorem topf_root {ω : 𝕜} {e : ℕ} (hη : (ω ^ 3) ^ e = 1) (M c j : ℕ) (hj : j ≤ csize M e c) :
    topf ω M e c j = (X - C ((ω ^ 3) ^ (c + 1))) ^ j := by
  unfold topf
  have hcard : (Ico (csize M e c - j) (csize M e c)).card = j := by
    simp only [Nat.card_Ico]; omega
  conv_rhs => rw [← hcard, ← prod_const]
  apply prod_congr rfl
  intro i _
  rw [pow_mul, node, pow_add, pow_mul, hη, one_pow, mul_one]

/-- The reduced basis is linearly independent: Chinese remainder argument plus the
degree count for the extra rows `s^i F`. -/
theorem bas_root_linearIndependent {ω : 𝕜} {e : ℕ} (he : 0 < e)
    (hη : IsPrimitiveRoot (ω ^ 3) e) (K M : ℕ) :
    LinearIndependent 𝕜 (bas ω K M e) := by
  classical
  let a : Fin e → 𝕜 := fun c => (ω ^ 3) ^ (c.val + 1)
  have ha : Function.Injective a := by
    intro c c' h
    have h1 := (QZeta3.Generic.primitive_pow_eq_iff_mod_eq hη he _ _).mp h
    exact Fin.ext (rep_mod_inj c.isLt c'.isLt h1)
  let m : Fin e → ℕ := fun c => csize M e c
  have hcp (c : Fin e) : clusterProd ω M e c = QZeta3.clusterFactor a m c :=
    clusterProd_root hη.pow_eq_one M c
  have hcplx (c : Fin e) : cplx ω M e c = QZeta3.clusterComplement a m c := by
    unfold cplx QZeta3.clusterComplement
    exact prod_congr rfl fun c' _ => hcp c'
  have hFp (c : Fin e) : Fp ω M e = QZeta3.clusterFactor a m c * QZeta3.clusterComplement a m c := by
    unfold Fp QZeta3.clusterComplement
    rw [← Finset.mul_prod_erase univ _ (mem_univ c)]
    simp only [hcp]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_sum_type] at hg
  -- cluster part
  let Q : Fin e → 𝕜[X] := fun c =>
    QZeta3.clusterCombination (a c) (m c) (fun j => g (Sum.inl ⟨c, j⟩))
  let E : 𝕜[X] := ∑ i : Fin (K - M), C (g (Sum.inr i)) * X ^ i.val
  have hP : (∑ x : CIdx M e, g (Sum.inl x) • bas ω K M e (Sum.inl x)) =
      ∑ c, QZeta3.clusterComplement a m c * Q c := by
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro c _
    simp only [bas, Q, QZeta3.clusterCombination, hcplx, Finset.mul_sum,
      Polynomial.smul_eq_C_mul]
    apply sum_congr rfl
    intro j _
    rw [topf_root hη.pow_eq_one M c j j.isLt.le]
    ring
  have hE : (∑ i : Fin (K - M), g (Sum.inr i) • bas ω K M e (Sum.inr i)) = E * Fp ω M e := by
    simp only [bas, E, Finset.sum_mul, Polynomial.smul_eq_C_mul]
    apply sum_congr rfl
    intro i _
    ring
  rw [hP, hE] at hg
  have hQ : ∀ c, Q c = 0 := by
    intro c
    by_cases hmc : m c = 0
    · simp only [Q, QZeta3.clusterCombination]
      apply Finset.sum_eq_zero
      intro j _
      exact absurd j.isLt (by omega)
    have hdvd : QZeta3.clusterFactor a m c ∣ QZeta3.clusterComplement a m c * Q c := by
      have h1 : QZeta3.clusterFactor a m c ∣
          (∑ c' ∈ univ.erase c, QZeta3.clusterComplement a m c' * Q c') + E * Fp ω M e := by
        apply dvd_add
        · apply Finset.dvd_sum
          intro c' hc'
          exact dvd_mul_of_dvd_left
            (QZeta3.clusterFactor_dvd_complement a m (Finset.mem_erase.mp hc').1.symm) _
        · rw [hFp c]
          exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      have he' := Finset.sum_erase_add univ (fun c' => QZeta3.clusterComplement a m c' * Q c')
        (mem_univ c)
      have : QZeta3.clusterComplement a m c * Q c =
          -((∑ c' ∈ univ.erase c, QZeta3.clusterComplement a m c' * Q c') + E * Fp ω M e) := by
        linear_combination hg + he'
      rw [this]
      exact dvd_neg.mpr h1
    have hdiv := (QZeta3.clusterFactor_coprime_complement a ha m c).dvd_of_dvd_mul_left hdvd
    apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hdiv
    simpa [QZeta3.clusterFactor] using
      QZeta3.clusterCombination_degree (a c) (m c) (Nat.pos_of_ne_zero hmc) _
  have hE0 : E = 0 := by
    have h0 : E * Fp ω M e = 0 := by
      have : (∑ c, QZeta3.clusterComplement a m c * Q c) = 0 := by simp [hQ]
      rw [this, zero_add] at hg
      exact hg
    exact (mul_eq_zero.mp h0).resolve_right (Fp_monic ω M e).ne_zero
  intro x
  rcases x with ⟨c, j⟩ | i
  · exact QZeta3.clusterCombination_zero (a c) (m c) _ (hQ c) j
  · have h := congrArg (fun P : 𝕜[X] => P.coeff i.val) hE0
    simp only [E, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro i' _ hi'
      rw [ite_eq_right]
      exact fun h' => hi' (Fin.ext h'.symm)
    · simp

end Reduction

/-! ### Transport to the Hankel indices -/

section Transport
variable {𝕜 : Type*} [Field 𝕜]

/-- The basis transported to `Fin K`. -/
noncomputable def basEquiv (K M e : ℕ) (he : 0 < e) (hMK : M ≤ K) : BIdx K M e ≃ Fin K :=
  (Fintype.equivFin (BIdx K M e)).trans (finCongr (card_BIdx he hMK))

noncomputable def Gbas (K M e : ℕ) (he : 0 < e) (hMK : M ≤ K) (i : Fin K) :
    (RatFunc 𝕜)[X] :=
  bas (RatFunc.X : RatFunc 𝕜) K M e ((basEquiv K M e he hMK).symm i)

theorem Gbas_natDegree_lt (K M e : ℕ) (he : 0 < e) (hMK : M ≤ K) (i : Fin K) :
    (Gbas (𝕜 := 𝕜) K M e he hMK i).natDegree < K :=
  bas_natDegree_lt _ he hMK _

theorem bas_coeff_mem (ω : 𝕜) (K M e : ℕ) (x : BIdx K M e) (j : ℕ) :
    (bas (RatFunc.X : RatFunc 𝕜) K M e x).coeff j ∈ regularAt ω := by
  have h := map_bas (regularAt ω).subtype (localBase ω) K M e x
  have hb : (regularAt ω).subtype (localBase ω) = RatFunc.X := rfl
  rw [hb] at h
  rw [← h, Polynomial.coeff_map]
  exact ((bas (localBase ω) K M e x).coeff j).property

noncomputable def localBasMatrix (ω : 𝕜) (K M e : ℕ) (he : 0 < e) (hMK : M ≤ K) :
    Matrix (Fin K) (Fin K) (regularAt ω) :=
  Matrix.of fun i j => (bas (localBase ω) K M e ((basEquiv K M e he hMK).symm i)).coeff j.val

theorem localBasMatrix_det_isUnit {ω : 𝕜} {K M e : ℕ} (he : 0 < e) (hMK : M ≤ K)
    (hη : IsPrimitiveRoot (ω ^ 3) e) : IsUnit (localBasMatrix ω K M e he hMK).det := by
  apply QZeta3.Generic.isUnit_of_localEval_ne_zero
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have hmap : (localBasMatrix ω K M e he hMK).map (localEval ω) =
      Matrix.of fun i j : Fin K => (bas ω K M e ((basEquiv K M e he hMK).symm i)).coeff j.val := by
    ext i j
    simp only [Matrix.map_apply, localBasMatrix, Matrix.of_apply]
    rw [← Polynomial.coeff_map, map_bas, localEval_localBase]
  rw [hmap]
  apply QZeta3.coeffMatrix_det_ne_zero
  · intro i
    exact bas_natDegree_lt ω he hMK _
  · exact (bas_root_linearIndependent he hη K M).comp _ (Equiv.injective _)

theorem polynomialChange_Gbas_eq (ω : 𝕜) (K M e : ℕ) (he : 0 < e) (hMK : M ≤ K) :
    (polynomialChange K (Gbas (𝕜 := 𝕜) K M e he hMK)).det =
      ((localBasMatrix ω K M e he hMK).det : RatFunc 𝕜) := by
  have he' : polynomialChange K (Gbas (𝕜 := 𝕜) K M e he hMK) =
      (localBasMatrix ω K M e he hMK).map (regularAt ω).subtype := by
    ext i j
    simp only [polynomialChange, Gbas, localBasMatrix, Matrix.of_apply, Matrix.map_apply]
    rw [← Polynomial.coeff_map, map_bas]
    rfl
  rw [he', ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

theorem polynomialChange_Gbas_det_ne_zero {ω : 𝕜} {K M e : ℕ} (he : 0 < e) (hMK : M ≤ K)
    (hη : IsPrimitiveRoot (ω ^ 3) e) :
    (polynomialChange K (Gbas (𝕜 := 𝕜) K M e he hMK)).det ≠ 0 := by
  rw [polynomialChange_Gbas_eq ω]
  exact (IsUnit.map (regularAt ω).subtype (localBasMatrix_det_isUnit he hMK hη)).ne_zero

theorem polynomialChange_Gbas_det_inv_mem {ω : 𝕜} {K M e : ℕ} (he : 0 < e) (hMK : M ≤ K)
    (hη : IsPrimitiveRoot (ω ^ 3) e) :
    (polynomialChange K (Gbas (𝕜 := 𝕜) K M e he hMK)).det⁻¹ ∈ regularAt ω := by
  obtain ⟨v, hv⟩ := localBasMatrix_det_isUnit he hMK hη
  rw [polynomialChange_Gbas_eq ω, ← hv]
  have h1 : ((v : regularAt ω) : RatFunc 𝕜) * ((v⁻¹ : (regularAt ω)ˣ) : regularAt ω) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv]
    rfl
  have h : ((v : regularAt ω) : RatFunc 𝕜)⁻¹ = ((v⁻¹ : (regularAt ω)ˣ) : regularAt ω) :=
    (eq_inv_of_mul_eq_one_right h1).symm
  rw [h]
  exact (((v⁻¹ : (regularAt ω)ˣ) : regularAt ω)).property

/-- Regularity of a scaled Gram determinant descends to the Hankel determinant. -/
theorem Delta_coeff_mem_of_gram (ω : 𝕜) (K M E : ℕ) (G : Fin K → (RatFunc 𝕜)[X])
    (hG : ∀ i, (G i).natDegree < K)
    (hU0 : (polynomialChange K G).det ≠ 0)
    (hUinv : (polynomialChange K G).det⁻¹ ∈ regularAt ω)
    (hnrm : nrm (RatFunc.X : RatFunc 𝕜) M ∈ regularAt ω)
    (hdet : ∀ i, uniformizer ω ^ E * (unnormalizedGram RatFunc.X K M G).det.coeff i ∈
      regularAt ω) (i : ℕ) :
    uniformizer ω ^ E * (Delta (RatFunc.X : RatFunc 𝕜) K M).coeff i ∈ regularAt ω := by
  have h1 := det_normalizedGram (RatFunc.X : RatFunc 𝕜) K M G hG
  rw [det_normalizedGram_eq_unnormalized] at h1
  have h2 : Delta (RatFunc.X : RatFunc 𝕜) K M = C (((polynomialChange K G).det)⁻¹ ^ 2) *
      (C (nrm (RatFunc.X : RatFunc 𝕜) M) ^ K * (unnormalizedGram RatFunc.X K M G).det) := by
    rw [h1, ← mul_assoc, map_pow, ← mul_pow, ← map_mul, inv_mul_cancel₀ hU0, map_one, one_pow,
      one_mul]
  rw [h2, ← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have := (regularAt ω).mul_mem ((regularAt ω).pow_mem hUinv 2)
    ((regularAt ω).mul_mem ((regularAt ω).pow_mem hnrm K) (hdet i))
  convert this using 1
  ring

end Transport

end QChi3.Denom
