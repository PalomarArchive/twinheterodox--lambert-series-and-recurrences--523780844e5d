module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasB.Statements
public import LucasB.BAdic.Entries

@[expose] public section

/-!
# [P] Proposition 3.1: the `b`-adic content of `Δ_K(X)` at `τ = 1/b`

Entry `(i, j)` of the matrix `X·[nrm·mLin(i+j)] + [nrm·mConst(i+j)]` defining `Delta 1 1 c₃ c₁ (1/b) K`
has both coefficients of `p`-adic norm `≤ ρ^{K(K+1) − (K−i−j)₊²}` (`entry_GBound`, `ρ = |b|_p`).
By convexity, `2 (K−i−j)₊² ≤ (K−2i)₊² + (K−2j)₊²` (`qpos_convex`), so along every permutation the
exponents add up to at least `K²(K+1) − ∑_i (K−2i)₊² = K²(K+1) − K(K+1)(K+2)/6 = G(K)`
(`sum_qpos_perm`, `sum_qpos_closed`, `Gc_cast`).  The Leibniz bound `det_coeff_le` finishes.

This is the proof of [P] §3 (Lemma 3.2 with convexity and Leibniz; Cauchy–Binet is not used); it needs no
re-centring `Y = X − Ξ̂` because the constant terms obey the same entrywise bound.
-/

open Polynomial Finset

namespace LucasB.BAdic

open LucasInd

/-! ### Combinatorics of the weights -/

theorem qpos_convex (x y z : ℤ) (h : 2 * z = x + y) : 2 * qpos z ≤ qpos x + qpos y := by
  unfold qpos
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy <;>
    rcases le_total z 0 with hz | hz <;>
    simp only [max_eq_left, max_eq_right, hx, hy, hz] <;> nlinarith [sq_nonneg (x - y)]

theorem sum_qpos_perm (K : ℕ) (σ : Equiv.Perm (Fin K)) :
    ∑ i : Fin K, qpos ((K : ℤ) - (((σ i : Fin K) : ℕ) + (i : ℕ) : ℕ)) ≤
      ∑ i : Fin K, qpos ((K : ℤ) - 2 * (i : ℕ)) := by
  have h : ∀ i : Fin K, 2 * qpos ((K : ℤ) - (((σ i : Fin K) : ℕ) + (i : ℕ) : ℕ)) ≤
      qpos ((K : ℤ) - 2 * ((σ i : Fin K) : ℕ)) + qpos ((K : ℤ) - 2 * (i : ℕ)) :=
    fun i => qpos_convex _ _ _ (by push_cast; ring)
  have h1 := Finset.sum_le_sum (s := univ) fun i _ => h i
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    Equiv.sum_comp σ (fun i : Fin K => qpos ((K : ℤ) - 2 * (i : ℕ)))] at h1
  linarith

theorem sum_qpos_step (K : ℕ) :
    ∑ i ∈ range (K + 2), qpos (((K + 2 : ℕ) : ℤ) - 2 * i) =
      ∑ i ∈ range K, qpos ((K : ℤ) - 2 * i) + ((K : ℤ) + 2) ^ 2 := by
  rw [sum_range_succ', sum_range_succ]
  have e1 : ∀ i ∈ range K, qpos (((K + 2 : ℕ) : ℤ) - 2 * ((i + 1 : ℕ) : ℤ)) =
      qpos ((K : ℤ) - 2 * i) := fun i _ => by congr 1; push_cast; ring
  rw [sum_congr rfl e1]
  have e2 : qpos (((K + 2 : ℕ) : ℤ) - 2 * ((K + 1 : ℕ) : ℤ)) = 0 := by
    unfold qpos; push_cast
    rw [max_eq_right (by linarith)]; ring
  have e3 : qpos (((K + 2 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) = ((K : ℤ) + 2) ^ 2 := by
    unfold qpos; push_cast
    rw [max_eq_left (by omega)]; ring
  rw [e2, e3]; ring

/-- `∑_{i<K} (K−2i)₊² = K(K+1)(K+2)/6`. -/
theorem sum_qpos_closed (K : ℕ) :
    6 * ∑ i ∈ range K, qpos ((K : ℤ) - 2 * i) = (K : ℤ) * (K + 1) * (K + 2) := by
  have key : ∀ K : ℕ, (6 * ∑ i ∈ range K, qpos ((K : ℤ) - 2 * i) = (K : ℤ) * (K + 1) * (K + 2)) ∧
      (6 * ∑ i ∈ range (K + 1), qpos (((K + 1 : ℕ) : ℤ) - 2 * i) =
        ((K + 1 : ℕ) : ℤ) * ((K + 1 : ℕ) + 1) * ((K + 1 : ℕ) + 2)) := by
    intro K
    induction K with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp [qpos]
    | succ K ih =>
      refine ⟨ih.2, ?_⟩
      have := sum_qpos_step K
      rw [show K + 1 + 1 = K + 2 by ring, this, mul_add, ih.1]
      push_cast; ring
  exact (key K).1

theorem Gc_cast (K : ℕ) :
    (Gc K : ℤ) = (K : ℤ) * (K * (K + 1)) - ∑ i : Fin K, qpos ((K : ℤ) - 2 * (i : ℕ)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => qpos ((K : ℤ) - 2 * (i : ℕ))) K]
  have h6 := sum_qpos_closed K
  have hN : K * (K + 1) * (K + 2) ≤ 6 * (K ^ 2 * (K + 1)) := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · have : K + 2 ≤ 6 * K := by omega
      calc K * (K + 1) * (K + 2) = K * (K + 1) * (K + 2) := rfl
        _ ≤ K * (K + 1) * (6 * K) := Nat.mul_le_mul_left _ this
        _ = 6 * (K ^ 2 * (K + 1)) := by ring
  have h6' : 6 * ∑ i ∈ range K, qpos ((K : ℤ) - 2 * i) = ((K * (K + 1) * (K + 2) : ℕ) : ℤ) := by
    rw [h6]; push_cast; ring
  have hM : (K : ℤ) * (K * (K + 1)) = ((K ^ 2 * (K + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [hM]
  unfold Gc
  generalize ∑ i ∈ range K, qpos ((K : ℤ) - 2 * i) = S at h6' ⊢
  generalize K ^ 2 * (K + 1) = M at hN ⊢
  generalize K * (K + 1) * (K + 2) = N at hN h6' ⊢
  omega

/-! ### The entries and the determinant -/

variable {b p : ℕ} [hp : Fact p.Prime]

/-- The matrix whose determinant is `Delta 1 1 c₃ c₁ (1/b) K`. -/
noncomputable def Mat (c₃ c₁ : ℤ) (b K : ℕ) : Matrix (Fin K) (Fin K) ℚ[X] :=
  (X : ℚ[X]) • (hankelLin 1 1 ((b : ℚ)⁻¹) K).map C + (hankelConst 1 1 c₃ c₁ ((b : ℚ)⁻¹) K).map C

theorem mul_norm_le {x y ρ : ℚ} (hρ : 0 < ρ) (n : ℕ) (q : ℤ) (hx : padicNorm p x = ρ ^ n)
    (hy : padicNorm p y ≤ ρ ^ (-q)) : padicNorm p (x * y) ≤ ρ ^ ((n : ℤ) - q) := by
  rw [padicNorm.mul, hx, sub_eq_add_neg, zpow_add₀ hρ.ne', zpow_natCast]
  exact mul_le_mul_of_nonneg_left hy (pow_nonneg hρ.le _)

variable (c₃ c₁ : ℤ)

theorem entry_GBound (hb : 2 ≤ b) (hpb : p ∣ b) (K : ℕ) (i j : Fin K) :
    GBound p (padicNorm p (b : ℚ) ^ (((K * (K + 1) : ℕ) : ℤ) -
      qpos ((K : ℤ) - ((i : ℕ) + (j : ℕ) : ℕ)))) (Mat c₃ c₁ b K i j) := by
  have hρ0 := rho_pos hb hpb
  intro m
  simp only [Mat, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, hankelLin, hankelConst,
    Matrix.of_apply, smul_eq_mul]
  rw [coeff_add, mul_comm X, coeff_C_mul_X, coeff_C]
  have hL := mul_norm_le hρ0 (K * (K + 1)) _ (nrm_norm K) (mLin_norm hb hpb K ((i : ℕ) + (j : ℕ)))
  have hC := mul_norm_le hρ0 (K * (K + 1)) _ (nrm_norm K)
    (mConst_norm c₃ c₁ hb hpb K ((i : ℕ) + (j : ℕ)))
  split_ifs with h1 h0
  · omega
  · simpa using hL
  · simpa using hC
  · simpa using zpow_nonneg hρ0.le _

theorem Delta_eq_det (b K : ℕ) : Delta 1 1 c₃ c₁ ((b : ℚ)⁻¹) K = (Mat c₃ c₁ b K).det := rfl

/-- [P] Proposition 3.1. -/
theorem badicContent {b : ℕ} (hb : 2 ≤ b) : BAdicContent c₃ c₁ b := by
  intro K i p hp hpb hc
  have := Fact.mk hp
  have hρ0 := rho_pos (p := p) hb hpb
  have hdet : GBound p (padicNorm p (b : ℚ) ^ (Gc K : ℤ)) (Delta 1 1 c₃ c₁ ((b : ℚ)⁻¹) K) := by
    rw [Delta_eq_det]
    refine det_coeff_le _ hρ0 rho_le_one _ _ (entry_GBound c₃ c₁ hb hpb K) fun σ => ?_
    rw [Finset.sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, Gc_cast, nsmul_eq_mul]
    have := sum_qpos_perm K σ
    push_cast at this ⊢
    linarith
  have h := hdet i
  have hρ : padicNorm p (b : ℚ) = (p : ℚ) ^ (-(multiplicity p b : ℤ)) := by
    rw [padicNorm.eq_zpow_of_ne_zero (bQ_ne_zero hb hpb), padicValRat.of_nat]
  rw [padicNorm.eq_zpow_of_ne_zero hc, hρ, ← zpow_mul] at h
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  rw [zpow_le_zpow_iff_right₀ hp1] at h
  rw [Nat.cast_mul, mul_comm]
  linarith

end LucasB.BAdic
