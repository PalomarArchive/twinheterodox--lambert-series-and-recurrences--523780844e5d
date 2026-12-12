module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasB.Even.Quotient

@[expose] public section

/-!
# The cap `3K` at roots of even order ([P] Theorem 5.1, "the bound 3K")

At a primitive `d`-th root of unity `ω` with `d = 2e` even, `π^{3K} Δ_K` has coefficients regular at
`ω` (`even_cap`).  Proof ([P] Theorem 4.4 with the round-robin basis):

* the round-robin basis `G_i = ∏_{b ≤ i}(s − x_b)` is monic of degree `i`, so its transition matrix is
  unitriangular (`rr_det`) and `Δ_K = nrm^K · det[L_X(G_i G_j/F)]` (`Delta_eq`);
* with the doubled weights `U i = 2u_i` of `Weights.lean`, put `A_i = ⌈−u_i⌉ = −⌊U_i/2⌋`,
  `B_j = ⌊−u_j⌋`; then `−(A_i + B_j) + 2 ≤ n_ϱ(i) + n_ϱ(j) − m_ϱ` for every cluster, so every entry of
  `[π^{A_i + B_j} L_X(G_i G_j/F)]` is regular (`entry_vge`), and `∑ (A_i + B_i) = −∑ U_i = 3K`.
-/

open Polynomial Finset

namespace LucasB.Even

open LucasInd LucasInd.Denom

variable (c₃ c₁ : ℤ)

local notation "Xr" => (RatFunc.X : RatFunc ℂ)

/-- The round-robin basis, indexed by `Fin K`. -/
noncomputable def rr (K : ℕ) (i : Fin K) : (RatFunc ℂ)[X] := G i.val

theorem rr_natDegree (K : ℕ) (i : Fin K) : (rr K i).natDegree < K := by
  rw [rr, G_natDegree]; exact i.isLt

theorem rr_det (K : ℕ) : (polynomialChange K (rr K)).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_eq_one
    intro i _
    simp only [polynomialChange, Matrix.of_apply, rr]
    have h := G_monic i.val
    rw [Monic, leadingCoeff, G_natDegree] at h
    exact h
  · intro i j hij
    simp only [polynomialChange, Matrix.of_apply, rr]
    apply coeff_eq_zero_of_natDegree_lt
    rw [G_natDegree]
    exact OrderDual.toDual_lt_toDual.mp hij

theorem Delta_eq (K : ℕ) :
    Delta 1 1 c₃ c₁ Xr K = C (nrm 1 Xr K) ^ K * (unnormalizedGram 1 1 c₃ c₁ Xr K (rr K)).det := by
  have h1 := det_normalizedGram (ε := 1) (δ := 1) (c₃ := c₃) (c₁ := c₁) Xr K (rr K) (rr_natDegree K)
  rw [det_normalizedGram_eq, rr_det, map_one, one_pow, one_mul] at h1
  exact h1.symm

theorem prod_zpow_eq {x : RatFunc ℂ} (hx : x ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ f i = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ hx]

/-- **The cap `3K` at roots of even order** ([P] Theorem 5.1). -/
theorem even_cap (K i d : ℕ) (hd : 2 ≤ d) (hdeven : d % 2 = 0) (he : d / 2 ≤ K) (ω : ℂ)
    (hω : IsPrimitiveRoot ω d) :
    LucasInd.Denom.uniformizer ω ^ (3 * K) * (LucasInd.Delta 1 1 c₃ c₁ (RatFunc.X : RatFunc ℂ) K).coeff i ∈
      LucasInd.Denom.regularAt ω := by
  classical
  clear he
  set e := d / 2 with he_def
  have hd2 : d = 2 * e := by omega
  have he0 : 0 < e := by omega
  rw [hd2] at hω
  have hω0 := ne_zero_e hω he0
  set π := uniformizer ω with hπ
  have hπ0 : π ≠ 0 := uniformizer_ne_zero ω
  let T := Polynomial.liftsRing (regularAt ω).subtype
  let A : Fin K → ℤ := fun a => -(U e K a.val / 2)
  let B : Fin K → ℤ := fun a => -U e K a.val + U e K a.val / 2
  let H := unnormalizedGram 1 1 c₃ c₁ Xr K (rr K)
  let M : Matrix (Fin K) (Fin K) (RatFunc ℂ)[X] :=
    Matrix.of fun a b => C (π ^ A a) * (C (π ^ B b) * H a b)
  have hM : ∀ a b, M a b ∈ T := by
    intro a b
    apply (coeff_mem_iff_lifts _ _).mp
    intro n
    simp only [M, Matrix.of_apply, coeff_C_mul]
    have hent := entry_vge c₃ c₁ hω he0 K a.val b.val (-(A a + B b)) (fun σ => by
      have h1 := U_le e σ K a.val he0
      have h2 := U_le e σ K b.val he0
      simp only [A, B]
      omega) n
    unfold VGe at hent
    rw [neg_neg, zpow_add₀ hπ0, mul_assoc] at hent
    exact hent
  have hdetM : M.det = C (π ^ (∑ a, A a)) * (C (π ^ (∑ a, B a)) * H.det) := by
    have h1 : M = Matrix.of fun a b => C (π ^ A a) *
        (Matrix.of fun a' b' => C (π ^ B b') * H a' b') a b := rfl
    rw [h1, Matrix.det_mul_column, Matrix.det_mul_row, ← map_prod, ← map_prod,
      prod_zpow_eq hπ0, prod_zpow_eq hπ0]
  have hsum : ∑ a, A a + ∑ a, B a = ((3 * K : ℕ) : ℤ) := by
    rw [← sum_add_distrib]
    have : ∀ a : Fin K, A a + B a = -U e K a.val := fun a => by simp only [A, B]; ring
    simp_rw [this]
    rw [sum_neg_distrib, Fin.sum_univ_eq_sum_range (fun x => U e K x) K, sum_U e K he0]
    push_cast
    ring
  have hnrm : nrm 1 Xr K ∈ regularAt ω := by
    unfold nrm
    rw [← inv_pow]
    exact (regularAt ω).mul_mem ((regularAt ω).pow_mem ((regularAt ω).neg_mem
      (regularAt ω).one_mem) K) ((regularAt ω).pow_mem (inv_w_mem_regularAt (Or.inl rfl) ω hω0) _)
  have hkey : C (π ^ (3 * K)) * Delta 1 1 c₃ c₁ Xr K = C (nrm 1 Xr K) ^ K * M.det := by
    rw [hdetM, Delta_eq, ← mul_assoc (C (π ^ (∑ a, A a))), ← map_mul, ← zpow_add₀ hπ0, hsum,
      zpow_natCast]
    ring
  have hmem : C (π ^ (3 * K)) * Delta 1 1 c₃ c₁ Xr K ∈ T := by
    rw [hkey]
    exact T.mul_mem (T.pow_mem (C_mem_lifts _ _ hnrm) K) (det_mem_subring T M hM)
  have := (coeff_mem_iff_lifts _ _).mpr hmem i
  rwa [coeff_C_mul] at this

end LucasB.Even
