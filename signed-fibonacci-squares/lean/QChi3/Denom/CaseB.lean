module

public import QChi3.Denom.Entries
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

/-!
# Case B: `d = 3e`

All tails are regular; the moments `ν_m` with `e ∣ m`, `3e ∤ m` have simple poles.
* Proper parts: periodicity of the tails on a cluster (Lemma 5.1) and integrality of residue
  sums give pole order `≤ max(0, m − 2 − j − k)`; weights `⌈γ''/2⌉`, `⌊γ''/2⌋`,
  `γ''_{l,j} = max(0, m_l − 2 − 2j)`.
* Polynomial parts: the polar part is `u⁻¹·B` with `B` the scaled matrix of the bilinear
  form `(f, g) ↦ Σ_{m ≥ e} [s^m](fg div F)·(uν_m)`, of rank `≤ ρ_e = (2K − M − e − 1)₊`.
* Determinant: rank expansion (`QZeta3.C_pow_mul_det_add_inv_mem_subring`).
([P] §5 case B, referee report item 4; paper `s6_cyclo.tex`, case B.)
`rank_quotient_functional_le` adapts `QZeta3.Generic.rank_quotient_moment_le` and
`det_weighted_eq'` copies `QZeta3.Generic.det_weighted_eq` (uplift-universal, Apache-2.0).
-/

open Polynomial Finset Matrix
open QZeta3.Generic (regularAt uniformizer uniformizer_mem uniformizer_ne_zero base_mem_regularAt
  inv_base_mem_regularAt difference_div_uniformizer_mem)

namespace QChi3.Denom

section Rank
variable {𝕃 : Type*} [Field 𝕃]

/-- The functional `Q ↦ Σ_{m ∈ supp Q, e ≤ m} Q_m b_m`. -/
noncomputable def ellB (b : ℕ → 𝕃) (e : ℕ) : 𝕃[X] →ₗ[𝕃] 𝕃 :=
  Polynomial.lsum (fun m => if e ≤ m then LinearMap.mulRight 𝕃 (b m) else 0)

theorem ellB_apply (b : ℕ → 𝕃) (e : ℕ) (Q : 𝕃[X]) :
    ellB b e Q = ∑ m ∈ Q.support.filter (fun m => e ≤ m), Q.coeff m * b m := by
  rw [Finset.sum_filter]
  change Q.sum _ = _
  rw [Polynomial.sum_def]
  apply sum_congr rfl
  intro m _
  by_cases h : e ≤ m <;> simp [h]

theorem ellB_vanish (b : ℕ → 𝕃) (e : ℕ) (Q : 𝕃[X]) (hQ : Q.natDegree < e) : ellB b e Q = 0 := by
  rw [ellB_apply]
  apply sum_eq_zero
  intro m hm
  obtain ⟨hm1, hm2⟩ := mem_filter.mp hm
  have := Polynomial.le_natDegree_of_mem_supp m hm1
  omega

/-- Rank bound for the polar bilinear form ([P] §5 case B, referee item 4). -/
theorem rank_quotient_functional_le {F : 𝕃[X]} (hF : F.Monic) {K M e : ℕ} (he : 0 < e)
    (hdeg : F.natDegree = M) (b : ℕ → 𝕃)
    (G : Fin K → 𝕃[X]) (hG : ∀ i, (G i).natDegree < K) :
    (Matrix.of fun i j => ellB b e ((G i * G j) /ₘ F)).rank ≤ 2 * K - M - e - 1 := by
  classical
  let U : Matrix (Fin K) (Fin K) 𝕃 := fun i j => (G i).coeff j.val
  let L : 𝕃[X] →ₗ[𝕃] 𝕃 := (ellB b e).comp (Polynomial.divByMonicHom F)
  let B₁ : Matrix (Fin K) (Fin K) 𝕃 := fun p q => L ((X : 𝕃[X]) ^ (p.val + q.val))
  have hexp (i : Fin K) : G i = ∑ j : Fin K, U i j • (X : 𝕃[X]) ^ j.val := by
    have h := (G i).as_sum_range_C_mul_X_pow' (hG i)
    rw [← Fin.sum_univ_eq_sum_range _ K] at h
    simpa only [U, Polynomial.smul_eq_C_mul] using h
  have heq : (Matrix.of fun i j => ellB b e ((G i * G j) /ₘ F)) = U * B₁ * U.transpose := by
    ext i j
    change L (G i * G j) = _
    rw [hexp i, hexp j]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← pow_add, map_sum, map_smul, smul_eq_mul]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro r _
    simp only [B₁]
    ring
  rw [heq]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
  let s : Finset (Fin K) := univ.filter (fun p => M + e < p.val + K)
  have hsupp : Function.support B₁.row ⊆ s := by
    rw [Function.support_subset_iff']
    intro p hp
    have hp' : p.val + K ≤ M + e := by simpa [s] using hp
    ext q
    show ellB b e ((X : 𝕃[X]) ^ (p.val + q.val) /ₘ F) = 0
    apply ellB_vanish
    rw [natDegree_divByMonic _ hF, natDegree_X_pow, hdeg]
    have := q.isLt
    omega
  refine (Matrix.rank_le_card_of_support_subset B₁ s hsupp).trans ?_
  have hcard : s.card ≤ (range (K - (M + e + 1 - K))).card := by
    apply Finset.card_le_card_of_injOn (fun p : Fin K => p.val - (M + e + 1 - K))
    · intro p hp
      have hp' : M + e < p.val + K := by simpa [s] using hp
      simp only [coe_range, Set.mem_Iio]
      have := p.isLt
      omega
    · intro p hp p' hp' h
      have h1 : M + e < p.val + K := by simpa [s] using hp
      have h2 : M + e < p'.val + K := by simpa [s] using hp'
      simp only at h
      exact Fin.ext (by omega)
  rw [card_range] at hcard
  omega

theorem det_weighted_eq' {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (τ : R) (A : Matrix ι ι R) (r c : ι → ℕ) :
    (Matrix.of fun i j => τ ^ (r i + c j) * A i j).det =
      τ ^ ((∑ i, r i) + (∑ i, c i)) * A.det := by
  have hA : (Matrix.of fun i j => τ ^ (r i + c j) * A i j) =
      Matrix.of fun i j => τ ^ (r i) * (Matrix.of fun k l => τ ^ (c l) * A k l) i j := by
    ext i j
    simp only [Matrix.of_apply, pow_add]
    ring
  rw [hA, Matrix.det_mul_column, Matrix.det_mul_row,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, pow_add]
  ring

end Rank

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- Case B weight of a basis index. -/
def wtB (M e : ℕ) {K : ℕ} : BIdx K M e → ℕ
  | Sum.inl p => csize M e p.1 - 2 - 2 * p.2.val
  | Sum.inr _ => 0

/-- The regular part of the moments: indices `m < e`. -/
noncomputable def Lsmall (e : ℕ) (Q : (RatFunc 𝕜)[X]) : RatFunc 𝕜 :=
  ∑ m ∈ Q.support.filter (fun m => ¬ e ≤ m), Q.coeff m * nu RatFunc.X m

/-- The scaled polar coefficients `u ν_m`. -/
noncomputable def polarCoeff (ω : 𝕜) (m : ℕ) : RatFunc 𝕜 :=
  uniformizer ω * nu (RatFunc.X : RatFunc 𝕜) m

theorem Lpoly_split (ω : 𝕜) (e : ℕ) (Q : (RatFunc 𝕜)[X]) :
    Lpoly RatFunc.X Q = Lsmall e Q + (uniformizer ω)⁻¹ * ellB (polarCoeff ω) e Q := by
  have hu := uniformizer_ne_zero ω
  unfold Lpoly Lsmall
  rw [ellB_apply, ← sum_filter_add_sum_filter_not Q.support (fun m => e ≤ m), add_comm,
    Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro m _
  rw [polarCoeff, mul_left_comm, inv_mul_cancel_left₀ hu]

theorem Lsmall_mem {ω : 𝕜} {e : ℕ} (hω : IsPrimitiveRoot ω (3 * e)) (Q : (RatFunc 𝕜)[X])
    (hQ : ∀ i, Q.coeff i ∈ regularAt ω) : Lsmall e Q ∈ regularAt ω := by
  apply (regularAt ω).sum_mem
  intro m hm
  have hme : m < e := by have := (mem_filter.mp hm).2; omega
  apply (regularAt ω).mul_mem (hQ m)
  by_cases hm0 : m = 0
  · subst hm0; simp [nu]
  · exact nu_mem_of_trin ω m (trin_ne_zero_caseB hω m (Nat.not_dvd_of_pos_of_lt (by omega) hme))

theorem ellB_polar_mem (ω : 𝕜) (hω : ω ≠ 0) (e : ℕ) (Q : (RatFunc 𝕜)[X])
    (hQ : ∀ i, Q.coeff i ∈ regularAt ω) : ellB (polarCoeff ω) e Q ∈ regularAt ω := by
  rw [ellB_apply]
  exact (regularAt ω).sum_mem fun m _ =>
    (regularAt ω).mul_mem (hQ m) (uniformizer_mul_nu_mem ω hω m)

theorem lin_coeff_mem (ω : 𝕜) (T : RatFunc 𝕜) (hT : T ∈ regularAt ω) (n : ℕ) :
    ((X : (RatFunc 𝕜)[X]) - C T).coeff n ∈ regularAt ω := by
  rw [coeff_sub, coeff_X, coeff_C]
  apply (regularAt ω).sub_mem
  · split_ifs
    · exact (regularAt ω).one_mem
    · exact (regularAt ω).zero_mem
  · split_ifs
    · exact hT
    · exact (regularAt ω).zero_mem

theorem lin_coeff_sub (T T' : RatFunc 𝕜) (n : ℕ) :
    ((X : (RatFunc 𝕜)[X]) - C T).coeff n - ((X : (RatFunc 𝕜)[X]) - C T').coeff n =
      if n = 0 then T' - T else 0 := by
  rw [← coeff_sub, show ((X : (RatFunc 𝕜)[X]) - C T) - (X - C T') = C (T' - T) by
    rw [map_sub]; ring, coeff_C]

/-- The product `N_{c,j} N_{c,k}`. -/
noncomputable abbrev Nprod (M e : ℕ) (c : Fin e) (j k : ℕ) : (RatFunc 𝕜)[X] :=
  cplx (RatFunc.X : RatFunc 𝕜) M e c * topf RatFunc.X M e c j *
    (cplx RatFunc.X M e c * topf RatFunc.X M e c k)

/-- Proper part of a same-cluster entry in case B: pole order `≤ m − 2 − j − k`. -/
theorem caseB_proper_same {ω : 𝕜} {e : ℕ} (hω : IsPrimitiveRoot ω (3 * e)) (he : 0 < e)
    {M : ℕ} (c : Fin e) {j k : ℕ} (hj : j < csize M e c) (hk : k < csize M e c) (w n : ℕ)
    (hw : csize M e c ≤ w + (j + k) + 2) :
    uniformizer ω ^ w * (∑ a ∈ Icc 1 M, C (rho M (Nprod (𝕜 := 𝕜) M e c j k) a) *
      (X - C (S RatFunc.X (3 * a)))).coeff n ∈ regularAt ω := by
  have hω0 : ω ≠ 0 := (hω.isUnit (by omega)).ne_zero
  have hη : IsPrimitiveRoot (ω ^ 3) e := hω.pow (by omega) rfl
  have hfc : ∀ l, (Nprod (𝕜 := 𝕜) M e c j k).coeff l ∈ regularAt ω :=
    mul_coeff_mem _ _ _ (bas_coeff_mem ω M M e (Sum.inl ⟨c, ⟨j, hj⟩⟩))
      (bas_coeff_mem ω M M e (Sum.inl ⟨c, ⟨k, hk⟩⟩))
  have hS (a : ℕ) : S (RatFunc.X : RatFunc 𝕜) (3 * a) ∈ regularAt ω := S_mem_caseB hω _
  have hrinv (a : ℕ) : ((RatFunc.X : RatFunc 𝕜) ^ (3 * a))⁻¹ ∈ regularAt ω := by
    rw [← inv_pow]; exact (regularAt ω).pow_mem (inv_base_mem_regularAt ω hω0) _
  have hr0 (a : ℕ) : (RatFunc.X : RatFunc 𝕜) ^ (3 * a) ≠ 0 := pow_ne_zero _ ratX_ne_zero
  set a0 := c.val + 1 with ha0
  let t : ℕ → RatFunc 𝕜 := fun a => ((X : (RatFunc 𝕜)[X]) - C (S RatFunc.X (3 * a))).coeff n
  let r : ℕ → RatFunc 𝕜 := fun a => (RatFunc.X : RatFunc 𝕜) ^ (3 * a)
  rw [finsetSum_coeff]
  simp only [coeff_C_mul]
  have hsplit : (∑ a ∈ Icc 1 M, rho M (Nprod (𝕜 := 𝕜) M e c j k) a * t a) =
      t a0 * (r a0)⁻¹ * (∑ a ∈ Icc 1 M, (Nprod (𝕜 := 𝕜) M e c j k).eval (r a) /
        (derivative (F (RatFunc.X : RatFunc 𝕜) M)).eval (r a)) +
      ∑ a ∈ Icc 1 M, rho M (Nprod (𝕜 := 𝕜) M e c j k) a * (t a - t a0 * r a * (r a0)⁻¹) := by
    rw [Finset.mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    have hρ : rho M (Nprod (𝕜 := 𝕜) M e c j k) a * r a =
        (Nprod (𝕜 := 𝕜) M e c j k).eval (r a) /
          (derivative (F (RatFunc.X : RatFunc 𝕜) M)).eval (r a) := by
      simp only [rho, r]
      rw [mul_comm ((RatFunc.X : RatFunc 𝕜) ^ (3 * a)), ← div_div, div_mul_cancel₀ _ (hr0 a)]
    linear_combination (t a0 * (r a0)⁻¹) * hρ
  change uniformizer ω ^ w * (∑ a ∈ Icc 1 M, rho M (Nprod (𝕜 := 𝕜) M e c j k) a * t a) ∈ _
  rw [hsplit, mul_add]
  apply (regularAt ω).add_mem
  · exact (regularAt ω).mul_mem ((regularAt ω).pow_mem (uniformizer_mem ω) _)
      ((regularAt ω).mul_mem ((regularAt ω).mul_mem (lin_coeff_mem ω _ (hS a0) n) (hrinv a0))
        (residue_sum_mem ω M _ hfc))
  rw [Finset.mul_sum, sum_Icc_eq_sum_clusters he]
  apply (regularAt ω).sum_mem
  intro c' _
  apply (regularAt ω).sum_mem
  intro i' hi'
  have hi'' := mem_range.mp hi'
  by_cases hc' : c' = c
  · subst hc'
    have hq : (t (node e c' i') - t a0 * r (node e c' i') * (r a0)⁻¹) / uniformizer ω ^ 1 ∈
        regularAt ω := by
      have h1 : (t (node e c' i') - t a0) / uniformizer ω ∈ regularAt ω := by
        simp only [t]
        rw [lin_coeff_sub]
        split_ifs
        · have := S_diff_div_mem (𝕜 := 𝕜) hω he a0 i'
          rw [show S (RatFunc.X : RatFunc 𝕜) (3 * a0) - S RatFunc.X (3 * node e c' i') =
            -(S RatFunc.X (3 * (a0 + e * i')) - S RatFunc.X (3 * a0)) by
              simp only [node, ha0]; ring, neg_div]
          exact (regularAt ω).neg_mem this
        · simp
      have h2 : (r a0 - r (node e c' i')) / uniformizer ω ∈ regularAt ω := by
        apply difference_div_uniformizer_mem
        rw [pow_mul, pow_mul, QZeta3.Generic.primitive_pow_eq_iff_mod_eq hη he, node_mod]
      have h3 : t a0 ∈ regularAt ω := lin_coeff_mem ω _ (hS a0) n
      have h4 : (r a0)⁻¹ ∈ regularAt ω := hrinv a0
      have h := (regularAt ω).add_mem h1 ((regularAt ω).mul_mem ((regularAt ω).mul_mem h3 h2) h4)
      have hr : r a0 * (r a0)⁻¹ = 1 := mul_inv_cancel₀ (hr0 a0)
      convert h using 1
      linear_combination (-(t a0) * (uniformizer ω)⁻¹) * hr
    have := residue_term_mem_of_zero hω0 he hη M c' hj hk hi'' _ w hq (by omega)
    rw [← mul_assoc]
    exact this
  · have h0 : (Nprod (𝕜 := 𝕜) M e c j k).eval ((RatFunc.X : RatFunc 𝕜) ^ (3 * node e c' i')) = 0 := by
      simp only [Nprod, eval_mul, cplx_eval_node_ne (𝕜 := 𝕜) M e c c' hc' i' hi'', zero_mul]
    rw [rho, h0]
    simp

theorem caseB_A_coeff {ω : 𝕜} {e : ℕ} (hω : IsPrimitiveRoot ω (3 * e)) (he : 0 < e) {K M : ℕ}
    (x y : BIdx K M e) (n : ℕ) :
    uniformizer ω ^ ((wtB M e x + 1) / 2 + wtB M e y / 2) *
      (C (Lsmall e ((bas (RatFunc.X : RatFunc 𝕜) K M e x * bas RatFunc.X K M e y) /ₘ
        F RatFunc.X M)) -
        ∑ a ∈ Icc 1 M, C (rho M (bas (RatFunc.X : RatFunc 𝕜) K M e x * bas RatFunc.X K M e y) a) *
          (X - C (S RatFunc.X (3 * a)))).coeff n ∈ regularAt ω := by
  have hfc : ∀ l, (bas (RatFunc.X : RatFunc 𝕜) K M e x * bas RatFunc.X K M e y).coeff l ∈
      regularAt ω := mul_coeff_mem _ _ _ (bas_coeff_mem ω K M e x) (bas_coeff_mem ω K M e y)
  rw [coeff_sub, mul_sub]
  apply (regularAt ω).sub_mem
  · rw [coeff_C]
    split_ifs
    · exact (regularAt ω).mul_mem ((regularAt ω).pow_mem (uniformizer_mem ω) _)
        (Lsmall_mem hω _ (quotient_coeff_mem_subring _ _ (base_mem_regularAt ω) M _ hfc))
    · rw [mul_zero]; exact (regularAt ω).zero_mem
  by_cases hsame : ∃ (c : Fin e) (j k : Fin (csize M e c)),
      x = Sum.inl ⟨c, j⟩ ∧ y = Sum.inl ⟨c, k⟩
  · obtain ⟨c, j, k, rfl, rfl⟩ := hsame
    rw [bas_inl, bas_inl]
    apply caseB_proper_same hω he c j.isLt k.isLt _ n
    have := weightB_entry (csize M e c) j.val k.val
    simp only [wtB]
    omega
  · have hzero : (∑ a ∈ Icc 1 M, C (rho M (bas (RatFunc.X : RatFunc 𝕜) K M e x *
        bas RatFunc.X K M e y) a) * (X - C (S RatFunc.X (3 * a)))) = 0 := by
      rw [sum_Icc_eq_sum_clusters he]
      apply sum_eq_zero
      intro c' _
      apply sum_eq_zero
      intro i' hi'
      rcases eval_bas_mul_cases (𝕜 := 𝕜) x y c' i' (mem_range.mp hi') with h0 | ⟨j, k, hx, hy⟩
      · rw [rho, h0]; simp
      · exact absurd ⟨c', j, k, hx, hy⟩ hsame
    rw [hzero, coeff_zero, mul_zero]
    exact (regularAt ω).zero_mem

theorem sum_wtB {e K M : ℕ} (he : 0 < e) :
    ∑ x : BIdx K M e, wtB M e x =
      (if e + 1 ≤ M then ∑ l ∈ Icc 1 e, (clusterSize M e l - 1) ^ 2 / 4 else 0) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [wtB, sum_const_zero, add_zero]
  rw [← clusterCostB_eq he]
  apply sum_congr rfl
  intro c _
  exact Fin.sum_univ_eq_sum_range (fun j => csize M e c - 2 - 2 * j) _

theorem Ebar_caseB (K M e : ℕ) (he : 0 < e) :
    Ebar K M (3 * e) = (if e + 1 ≤ M then ∑ l ∈ Icc 1 e, (clusterSize M e l - 1) ^ 2 / 4 else 0) +
      (2 * K - M - e - 1) := by
  unfold Ebar
  have h3 : 3 * e / 3 = e := by omega
  rw [ite_eq_right (by omega), ite_eq_right (by omega : ¬ (3 * e % 3 ≠ 0)), h3]

/-- Proposition 5, case B. -/
theorem caseB_local {ω : 𝕜} {e : ℕ} (hω : IsPrimitiveRoot ω (3 * e)) (he : 0 < e)
    (K M i : ℕ) (hMK : M ≤ K) :
    uniformizer ω ^ Ebar K M (3 * e) * (Delta (RatFunc.X : RatFunc 𝕜) K M).coeff i ∈
      regularAt ω := by
  classical
  have hω0 : ω ≠ 0 := (hω.isUnit (by omega)).ne_zero
  have hη : IsPrimitiveRoot (ω ^ 3) e := hω.pow (by omega) rfl
  set eqv := basEquiv K M e he hMK
  set G := Gbas (𝕜 := 𝕜) K M e he hMK
  let r : Fin K → ℕ := fun l => (wtB M e (eqv.symm l) + 1) / 2
  let cw : Fin K → ℕ := fun l => wtB M e (eqv.symm l) / 2
  let T := Polynomial.liftsRing (regularAt ω).subtype
  have hCT (x : RatFunc 𝕜) (hx : x ∈ regularAt ω) : C x ∈ T :=
    (Polynomial.lifts_iff_liftsRing _ _).mp (Polynomial.C'_mem_lifts ⟨⟨x, hx⟩, rfl⟩)
  let Qm : Fin K → Fin K → (RatFunc 𝕜)[X] := fun l l' => (G l * G l') /ₘ F RatFunc.X M
  let P : Fin K → Fin K → (RatFunc 𝕜)[X] := fun l l' =>
    ∑ a ∈ Icc 1 M, C (rho M (G l * G l') a) * (X - C (S RatFunc.X (3 * a)))
  let A : Matrix (Fin K) (Fin K) (RatFunc 𝕜)[X] := fun l l' =>
    C (uniformizer ω ^ (r l + cw l')) * (C (Lsmall e (Qm l l')) - P l l')
  let B : Matrix (Fin K) (Fin K) (RatFunc 𝕜) := fun l l' =>
    uniformizer ω ^ (r l + cw l') * ellB (polarCoeff ω) e (Qm l l')
  have hA : ∀ l l', A l l' ∈ T := by
    intro l l'
    apply (QZeta3.Generic.coeff_mem_iff_lifts _ _).mp
    intro n
    simp only [A, coeff_C_mul]
    exact caseB_A_coeff hω he (eqv.symm l) (eqv.symm l') n
  have hB : ∀ l l', C (B l l') ∈ T := by
    intro l l'
    apply hCT
    apply (regularAt ω).mul_mem ((regularAt ω).pow_mem (uniformizer_mem ω) _)
    apply ellB_polar_mem ω hω0
    exact quotient_coeff_mem_subring _ _ (base_mem_regularAt ω) M _
      (mul_coeff_mem _ _ _ (bas_coeff_mem ω K M e _) (bas_coeff_mem ω K M e _))
  have hrank : B.rank ≤ 2 * K - M - e - 1 := by
    have hB0 := rank_quotient_functional_le (F_monic (RatFunc.X : RatFunc 𝕜) M) he
      (F_natDegree _ M) (polarCoeff ω) G (Gbas_natDegree_lt K M e he hMK)
    have heq : B = Matrix.diagonal (fun l => uniformizer ω ^ (r l)) *
        (Matrix.of fun l l' => ellB (polarCoeff ω) e ((G l * G l') /ₘ F RatFunc.X M)) *
        Matrix.diagonal (fun l' => uniformizer ω ^ (cw l')) := by
      ext l l'
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [B, Qm, Matrix.of_apply, pow_add]
      ring
    rw [heq]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hB0)
  have hmem := QZeta3.C_pow_mul_det_add_inv_mem_subring T (uniformizer ω)
    (uniformizer_ne_zero ω) (hCT _ (uniformizer_mem ω)) A B hA hB _ hrank
  have hentry : ∀ l l', A l l' + C (uniformizer ω)⁻¹ * C (B l l') =
      C (uniformizer ω) ^ (r l + cw l') * unnormalizedGram (RatFunc.X : RatFunc 𝕜) K M G l l' := by
    intro l l'
    rw [show unnormalizedGram (RatFunc.X : RatFunc 𝕜) K M G l l' =
        C (Lsmall e (Qm l l')) + C ((uniformizer ω)⁻¹ * ellB (polarCoeff ω) e (Qm l l')) -
          P l l' from by
      simp only [unnormalizedGram, Matrix.of_apply, momentPolynomial_eq, Lpoly_split ω e, map_add]
      rfl]
    simp only [A, B, map_mul, map_pow]
    ring
  have heq : A + (C (uniformizer ω)⁻¹) • B.map C = Matrix.of fun l l' =>
      C (uniformizer ω) ^ (r l + cw l') * unnormalizedGram (RatFunc.X : RatFunc 𝕜) K M G l l' := by
    apply Matrix.ext
    intro l l'
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.of_apply]
    exact hentry l l'
  rw [heq, det_weighted_eq'] at hmem
  have hsum : (∑ l, r l) + (∑ l, cw l) =
      (if e + 1 ≤ M then ∑ l ∈ Icc 1 e, (clusterSize M e l - 1) ^ 2 / 4 else 0) := by
    rw [← sum_add_distrib]
    have h1 : ∀ l, r l + cw l = wtB M e (eqv.symm l) := fun l => by
      simp only [r, cw]; omega
    simp_rw [h1]
    rw [Equiv.sum_comp eqv.symm (fun x => wtB M e x), sum_wtB he]
  rw [hsum, ← mul_assoc, ← pow_add] at hmem
  apply Delta_coeff_mem_of_gram ω K M _ G (Gbas_natDegree_lt K M e he hMK)
    (polynomialChange_Gbas_det_ne_zero he hMK hη) (polynomialChange_Gbas_det_inv_mem he hMK hη)
  · exact (regularAt ω).mul_mem ((regularAt ω).pow_mem
      ((regularAt ω).neg_mem (regularAt ω).one_mem) M)
      ((regularAt ω).pow_mem (base_mem_regularAt ω) _)
  · intro n
    have := (QZeta3.Generic.coeff_mem_iff_lifts _ _).mpr hmem n
    rw [← map_pow, coeff_C_mul] at this
    rw [Ebar_caseB K M e he, add_comm]
    exact this

end QChi3.Denom
