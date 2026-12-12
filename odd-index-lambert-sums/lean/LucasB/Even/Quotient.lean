module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasB.Even.Entries

@[expose] public section

/-!
# The Gram entries in the round-robin basis ([P] Lemma 4.3, `d = 2e` even)

* `mod_eq_lagrange`: `f mod F = ∑_a f(x_a)/F'(x_a) · ∏_{b ≠ a} (s − x_b)` (Lagrange).
* `wt_quot` ([P] Lemma 4.3(2)): `wt_z(G_i G_j /ₘ F) ≥ N` at every `z = ω^{2σ}` when
  `N ≤ n_ϱ(i) + n_ϱ(j) − m_ϱ` for every cluster.
* `entry_vge`: every coefficient of `L_X(G_i G_j / F) = L(q_{ij}) − (pole part)` has valuation `≥ E`
  when `E + 2 ≤ n_ϱ(i) + n_ϱ(j) − m_ϱ` for every cluster (so `E_{ij} ≥ Λ_{ij}` in [P]'s notation).
-/

open Polynomial Finset

namespace LucasB.Even

open LucasInd LucasInd.Denom

variable (c₃ c₁ : ℤ)

local notation "Xr" => (RatFunc.X : RatFunc ℂ)

/-- Lagrange interpolation of the remainder modulo `F`. -/
theorem mod_eq_lagrange (K : ℕ) (f : (RatFunc ℂ)[X]) :
    f %ₘ F 1 Xr K = ∑ a ∈ Icc 1 K,
      C (f.eval (node 1 Xr a) / (derivative (F 1 Xr K)).eval (node 1 Xr a)) *
        ∏ b ∈ (Icc 1 K).erase a, (X - C (node 1 Xr b)) := by
  have hmon : (F 1 Xr K).Monic := F_monic _ K
  have hdeg : (f %ₘ F 1 Xr K).degree < #(Icc 1 K) := by
    have := degree_modByMonic_lt f hmon
    rw [degree_eq_natDegree hmon.ne_zero, F_natDegree] at this
    rwa [Nat.card_Icc, Nat.add_sub_cancel]
  rw [Lagrange.eq_interpolate (node_injOn K) hdeg, Lagrange.interpolate_apply]
  apply sum_congr rfl
  intro a ha
  have hFa : (F 1 Xr K).eval (node 1 Xr a) = 0 := by
    rw [F, eval_prod]; exact prod_eq_zero ha (by simp)
  have hr : (f %ₘ F 1 Xr K).eval (node 1 Xr a) = f.eval (node 1 Xr a) := by
    have h := congrArg (eval (node 1 Xr a)) (modByMonic_add_div f (F 1 Xr K))
    simp only [eval_add, eval_mul, hFa, zero_mul, add_zero] at h
    exact h
  rw [hr, Lagrange.basis]
  simp only [Lagrange.basisDivisor]
  rw [prod_mul_distrib, ← map_prod, ← mul_assoc, ← map_mul, prod_inv_distrib,
    ← derivative_F_eval_eq_prod _ K a ha, div_eq_mul_inv]

variable {ω : ℂ} {e : ℕ} (hω : IsPrimitiveRoot ω (2 * e)) (he : 0 < e)
include hω he

theorem wt_G (σ n : ℕ) : Wt ω ((G n).comp (Tsub (ω ^ (2 * σ)))) (cnt e σ n) :=
  wt_prod_factors hω he σ (Icc 1 n) (fun _ hb => (mem_Icc.mp hb).1)

/-- [P] Lemma 4.3(2). -/
theorem wt_quot (K i j σ : ℕ) (N : ℤ)
    (hN : ∀ σ', N ≤ (cnt e σ' i : ℤ) + cnt e σ' j - cnt e σ' K) :
    Wt ω (((G i * G j) /ₘ F 1 Xr K).comp (Tsub (ω ^ (2 * σ)))) N := by
  have hmon : (F 1 Xr K).Monic := F_monic _ K
  have hFprod : F 1 Xr K = ∏ b ∈ Icc 1 K, (X - C (node 1 Xr b)) := rfl
  apply wt_of_mul_prod hω he σ (Icc 1 K) (fun b hb => (mem_Icc.mp hb).1) _ N
  rw [← mul_comp, ← hFprod]
  have hqF : ((G i * G j) /ₘ F 1 Xr K) * F 1 Xr K = G i * G j - (G i * G j) %ₘ F 1 Xr K := by
    have := modByMonic_add_div (G i * G j) (F 1 Xr K)
    rw [mul_comm]
    exact eq_sub_of_add_eq' this
  rw [hqF, sub_comp]
  change Wt ω _ (N + (cnt e σ K : ℤ))
  apply wt_sub
  · rw [mul_comp]
    exact wt_mono (wt_mul (wt_G hω he σ i) (wt_G hω he σ j)) (by have := hN σ; omega)
  · rw [mod_eq_lagrange, ← coe_compRingHom_apply, map_sum]
    apply wt_sum
    intro a ha
    rw [map_mul, coe_compRingHom_apply, coe_compRingHom_apply, C_comp]
    have hres := vge_residue hω he K i j a ha
    have hP := wt_prod_factors hω he σ ((Icc 1 K).erase a)
      (fun b hb => (mem_Icc.mp (mem_erase.mp hb).2).1)
    have hcard : (cnt e σ K : ℤ) - 1 ≤
        ((((Icc 1 K).erase a).filter (fun b => e ∣ σ + b)).card : ℕ) := by
      rw [filter_erase]
      have := pred_card_le_card_erase (s := (Icc 1 K).filter (fun b => e ∣ σ + b)) (a := a)
      unfold cnt
      omega
    exact wt_mono (wt_mul (wt_C hres) hP) (by have := hN (a * (e - 1)); omega)

/-- Every coefficient of the Gram entry `L_X(G_i G_j / F)` has valuation `≥ E`. -/
theorem entry_vge (K i j : ℕ) (E : ℤ)
    (hE : ∀ σ, E + 2 ≤ (cnt e σ i : ℤ) + cnt e σ j - cnt e σ K) (n : ℕ) :
    VGe ω ((momentPolynomial 1 1 c₃ c₁ Xr K (G i * G j)).coeff n) E := by
  have hω0 := ne_zero_e hω he
  unfold momentPolynomial
  rw [coeff_sub]
  apply vge_sub
  · rw [coeff_C]
    split_ifs
    · have hq : ∀ k, ((G i * G j) /ₘ F 1 Xr K).coeff k ∈ regularAt ω := by
        apply quotient_coeff_mem (regularAt ω) Xr (inv_w_mem_regularAt (Or.inl rfl) ω hω0) K
        intro k
        apply (coeff_mem_iff_lifts _ _).mpr
        exact Subring.mul_mem _ ((coeff_mem_iff_lifts _ _).mp (G_coeff_mem hω he i))
          ((coeff_mem_iff_lifts _ _).mp (G_coeff_mem hω he j))
      have := vge_Lpoly c₃ c₁ hω (by omega) (dvd_mul_right 2 e) _ hq (E + 2)
        (fun σ => wt_quot hω he K i j σ (E + 2) (fun σ' => hE σ'))
      simpa using this
    · exact vge_zero _
  · unfold properPart
    rw [finsetSum_coeff]
    apply vge_sum
    intro a ha
    rw [coeff_C_mul]
    have hres := vge_residue hω he K i j a ha
    have hS : VGe ω (S 1 1 c₃ c₁ Xr a) (-3) := by
      have := uniformizer_cube_mul_S_mem (δ := 1) (c₃ := c₃) (c₁ := c₁) (Or.inl rfl) ω hω0 a
      unfold VGe
      rw [neg_neg]
      exact_mod_cast this
    have h2 : (wrho 1 1 Xr ^ a) ∈ regularAt ω :=
      by simpa [wrho] using (regularAt ω).pow_mem (base_mem_regularAt ω) a
    have hc : VGe ω ((G i * G j).eval (node 1 Xr a) * (wrho 1 1 Xr ^ a) /
        (derivative (F 1 Xr K)).eval (node 1 Xr a)) (E + 3) := by
      rw [mul_comm _ (wrho 1 1 Xr ^ a), mul_div_assoc]
      exact vge_mul' (vge_of_mem h2) hres (by have := hE (a * (e - 1)); omega)
    have hcoef : VGe ω ((X - C (S 1 1 c₃ c₁ Xr a)).coeff n) (-3) := by
      rw [coeff_sub, coeff_X, coeff_C]
      apply vge_sub
      · split_ifs
        · exact vge_mono (vge_of_mem (regularAt ω).one_mem) (by norm_num)
        · exact vge_zero _
      · split_ifs
        · exact hS
        · exact vge_zero _
    exact vge_mul' hc hcoef (by omega)

end LucasB.Even
