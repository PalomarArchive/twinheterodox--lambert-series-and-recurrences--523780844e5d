module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasB.Defs
public import LucasB.BAdic.Gauss

@[expose] public section

/-!
# `p`-adic sizes of the ingredients at `τ = 1/b`

Fix `b ≥ 2` and a prime `p ∣ b`; write `ρ = |b|_p < 1`.  At `τ = 1/b`, `ε = 1`:

* the nodes are `x_a = b^{2a}`, and `|x_a − x_c|_p = ρ^{2 min(a,c)}` (`diff_norm`), so
  `|F_K'(x_a)|_p = ρ^{2aK − a² − a}` (`derivF_norm`, `sum_min`);
* `|ν_j|_p ≤ 1`, `|ψ_N|_p ≤ 1`, `|S_a|_p ≤ 1`, and `L(s^k /ₘ F_K)` is `p`-integral;
* hence `|res_a τ^a|_p ≤ ρ^{−(K−k)₊²}` (`res_norm`), and the same bound holds for `mLin` and
  `mConst` (`mLin_norm`, `mConst_norm`); `|nrm|_p = ρ^{K(K+1)}` (`nrm_norm`).
-/

open Polynomial Finset

namespace LucasB.BAdic

open LucasInd

set_option linter.unusedSectionVars false

/-- `(t)₊²`. -/
def qpos (t : ℤ) : ℤ := max t 0 ^ 2

theorem qpos_nonneg (t : ℤ) : 0 ≤ qpos t := sq_nonneg _

variable {b p : ℕ} [hp : Fact p.Prime]

section Basic

variable (hb : 2 ≤ b) (hpb : p ∣ b)
include hb hpb

theorem bQ_ne_zero : (b : ℚ) ≠ 0 := by
  have : b ≠ 0 := by omega
  exact_mod_cast this

theorem rho_pos : 0 < padicNorm p (b : ℚ) :=
  lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero (bQ_ne_zero hb hpb)).symm

omit hb hpb in
theorem rho_le_one : padicNorm p (b : ℚ) ≤ 1 := padicNorm.of_nat b

theorem pn_pow_sub_one {n : ℕ} (hn : 1 ≤ n) : padicNorm p ((b : ℚ) ^ n - 1) = 1 := by
  have he : ((b : ℚ) ^ n - 1) = (((b : ℤ) ^ n - 1 : ℤ) : ℚ) := by push_cast; ring
  rw [he, padicNorm.int_eq_one_iff]
  intro h
  have h2 : (p : ℤ) ∣ (b : ℤ) ^ n := dvd_pow (Int.natCast_dvd_natCast.mpr hpb) (by omega)
  have h3 : (p : ℤ) ∣ 1 := by
    have := dvd_sub h2 h
    simpa using this
  have := Int.eq_one_of_dvd_one (by positivity) h3
  have := hp.out.one_lt
  omega

theorem pow_sub_one_ne_zero {n : ℕ} (hn : 1 ≤ n) : (b : ℚ) ^ n - 1 ≠ 0 := by
  intro h
  have := pn_pow_sub_one hb hpb hn
  rw [h, padicNorm.zero] at this
  exact zero_ne_one this

end Basic

theorem node_eq (a : ℕ) : node 1 ((b : ℚ)⁻¹) a = (b : ℚ) ^ (2 * a) := by
  simp [node, wpar, ← pow_mul]

theorem nrm_eq (K : ℕ) : nrm 1 ((b : ℚ)⁻¹) K = (-1) ^ K * (b : ℚ) ^ (K * (K + 1)) := by
  have h := node_eq (b := b) (AK K)
  rw [node] at h
  rw [nrm, h, AK, Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self K)]

theorem nrm_norm (K : ℕ) :
    padicNorm p (nrm 1 ((b : ℚ)⁻¹) K) = padicNorm p (b : ℚ) ^ (K * (K + 1)) := by
  rw [nrm_eq, padicNorm.mul, pn_pow, pn_pow, padicNorm.neg, padicNorm.one, one_pow, one_mul]

variable (c₃ c₁ : ℤ)

section Moments

variable (hb : 2 ≤ b) (hpb : p ∣ b)
include hb hpb

theorem nu_norm (j : ℕ) : padicNorm p (nu 1 1 c₃ c₁ ((b : ℚ)⁻¹) j) ≤ 1 := by
  have hb0 := bQ_ne_zero hb hpb
  set B : ℚ := (b : ℚ) ^ (2 * j + 1) with hBdef
  have hB0 : B ≠ 0 := pow_ne_zero _ hb0
  have hB1 : B - 1 ≠ 0 := pow_sub_one_ne_zero hb hpb (by omega)
  have hα : alpha 1 1 ((b : ℚ)⁻¹) j = B⁻¹ := by
    simp only [alpha, wpar, Int.cast_one, one_mul, hBdef, inv_pow, pow_succ]
    ring
  have hν : nu 1 1 c₃ c₁ ((b : ℚ)⁻¹) j = ((c₃ * (j * (j + 1) : ℕ) + c₁ : ℤ) : ℚ) * (B - 1)⁻¹ := by
    rw [nu, hα]
    have h1 : (1 : ℚ) - B⁻¹ ≠ 0 := by
      rw [show (1 : ℚ) - B⁻¹ = (B - 1) / B by field_simp]
      exact div_ne_zero hB1 hB0
    field_simp
    push_cast
    ring
  rw [hν, padicNorm.mul, pn_inv, pn_pow_sub_one hb hpb (by omega), inv_one, mul_one]
  exact pn_intCast_le _

theorem psi_norm {N : ℕ} (hN : 1 ≤ N) : padicNorm p (psi 1 1 c₃ c₁ ((b : ℚ)⁻¹) N) ≤ 1 := by
  have hb0 := bQ_ne_zero hb hpb
  obtain ⟨c, hcdef⟩ : ∃ c : ℚ, c = (b : ℚ) ^ N := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hcdef ▸ pow_ne_zero _ hb0
  have hc2 : c ^ 2 = (b : ℚ) ^ (2 * N) := by rw [hcdef, ← pow_mul, mul_comm]
  have hc1 : c ^ 2 - 1 ≠ 0 := by
    rw [hc2]; exact pow_sub_one_ne_zero hb hpb (by omega)
  have e1 : ((b : ℚ)⁻¹) ^ N = c⁻¹ := by rw [hcdef, inv_pow]
  have e2 : wpar 1 ((b : ℚ)⁻¹) ^ N = (c ^ 2)⁻¹ := by
    rw [hcdef, wpar, Int.cast_one, one_mul, ← pow_mul, ← pow_mul, inv_pow, Nat.mul_comm 2 N]
  have hψ : psi 1 1 c₃ c₁ ((b : ℚ)⁻¹) N =
      (2 * c₃ : ℤ) * c ^ 3 / (c ^ 2 - 1) ^ 3 + (c₁ : ℚ) * c / (c ^ 2 - 1) := by
    rw [psi, Int.cast_one, one_mul, e1, e2]
    have h1 : (1 : ℚ) - (c ^ 2)⁻¹ = (c ^ 2 - 1) / c ^ 2 := by field_simp
    rw [h1]
    push_cast
    field_simp
  have hd : padicNorm p (c ^ 2 - 1) = 1 := by
    rw [hc2, pn_pow_sub_one hb hpb (by omega)]
  have hc : padicNorm p c ≤ 1 := by
    rw [hcdef, pn_pow]; exact pow_le_one₀ (padicNorm.nonneg _) rho_le_one
  rw [hψ]
  refine padicNorm.nonarchimedean.trans (max_le ?_ ?_)
  · rw [padicNorm.div, pn_pow, hd, one_pow, div_one, padicNorm.mul, pn_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (padicNorm.nonneg _) _) (pn_intCast_le _)).trans
      (pow_le_one₀ (padicNorm.nonneg _) hc)
  · rw [padicNorm.div, hd, div_one, padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (pn_intCast_le _)).trans hc

theorem S_norm (a : ℕ) : padicNorm p (S 1 1 c₃ c₁ ((b : ℚ)⁻¹) a) ≤ 1 :=
  padicNorm.sum_le' (fun _ hN => psi_norm c₃ c₁ hb hpb (mem_Icc.mp hN).1) zero_le_one

end Moments

/-! ### The derivative of `F_K` at a node -/

theorem derivF_eval (K a : ℕ) (ha : a ∈ Icc 1 K) :
    (derivative (F 1 ((b : ℚ)⁻¹) K)).eval (node 1 ((b : ℚ)⁻¹) a) =
      ∏ c ∈ (Icc 1 K).erase a, (node 1 ((b : ℚ)⁻¹) a - node 1 ((b : ℚ)⁻¹) c) := by
  have hF : F 1 ((b : ℚ)⁻¹) K = (X - C (node 1 ((b : ℚ)⁻¹) a)) *
      ∏ c ∈ (Icc 1 K).erase a, (X - C (node 1 ((b : ℚ)⁻¹) c)) :=
    (Finset.mul_prod_erase _ _ ha).symm
  rw [hF, Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C]
  simp [Polynomial.eval_prod]

theorem sum_min_le (a : ℕ) : ∀ K, K ≤ a → ∑ c ∈ Icc 1 K, 2 * min a c = K * (K + 1) := by
  intro K
  induction K with
  | zero => intro _; simp
  | succ K ih =>
    intro hK
    rw [sum_Icc_succ_top (by omega), ih (by omega), min_eq_right hK]
    ring

theorem sum_min_ge (a K : ℕ) (hK : a ≤ K) :
    ∑ c ∈ Icc 1 K, 2 * min a c + a * (a + 1) = 2 * a * K + 2 * a := by
  induction K, hK using Nat.le_induction with
  | base => rw [sum_min_le a a le_rfl]; ring
  | succ K hK ih =>
    rw [sum_Icc_succ_top (by omega), min_eq_left (by omega)]
    linarith

/-- `∑_{c ≠ a} 2 min(a, c) = 2aK − a² − a`. -/
theorem sum_min (K a : ℕ) (ha : a ∈ Icc 1 K) :
    ∑ c ∈ (Icc 1 K).erase a, 2 * min a c + a * (a + 1) = 2 * a * K := by
  have h1 := Finset.sum_erase_add (Icc 1 K) (fun c => 2 * min a c) ha
  have h2 := sum_min_ge a K (mem_Icc.mp ha).2
  simp only [min_self] at h1
  omega

section Residues

variable (hb : 2 ≤ b) (hpb : p ∣ b)
include hb hpb

theorem diff_norm {a c : ℕ} (hac : a ≠ c) :
    padicNorm p (node 1 ((b : ℚ)⁻¹) a - node 1 ((b : ℚ)⁻¹) c) =
      padicNorm p (b : ℚ) ^ (2 * min a c) := by
  rw [node_eq, node_eq]
  rcases Nat.lt_or_gt_of_ne hac with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    have e : (b : ℚ) ^ (2 * a) - (b : ℚ) ^ (2 * (a + d + 1)) =
        -((b : ℚ) ^ (2 * a) * ((b : ℚ) ^ (2 * (d + 1)) - 1)) := by
      rw [show 2 * (a + d + 1) = 2 * a + 2 * (d + 1) by ring, pow_add]; ring
    rw [e, padicNorm.neg, padicNorm.mul, pn_pow_sub_one hb hpb (by omega), mul_one, pn_pow,
      min_eq_left (by omega)]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    have e : (b : ℚ) ^ (2 * (c + d + 1)) - (b : ℚ) ^ (2 * c) =
        (b : ℚ) ^ (2 * c) * ((b : ℚ) ^ (2 * (d + 1)) - 1) := by
      rw [show 2 * (c + d + 1) = 2 * c + 2 * (d + 1) by ring, pow_add]; ring
    rw [e, padicNorm.mul, pn_pow_sub_one hb hpb (by omega), mul_one, pn_pow,
      min_eq_right (by omega)]

theorem derivF_norm (K a : ℕ) (ha : a ∈ Icc 1 K) :
    padicNorm p ((derivative (F 1 ((b : ℚ)⁻¹) K)).eval (node 1 ((b : ℚ)⁻¹) a)) =
      padicNorm p (b : ℚ) ^ (∑ c ∈ (Icc 1 K).erase a, 2 * min a c) := by
  rw [derivF_eval K a ha, pn_prod, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun c hc => diff_norm hb hpb (Ne.symm (mem_erase.mp hc).1)

/-- `|res_a τ^a|_p ≤ ρ^{−(K−k)₊²}`. -/
theorem res_norm (K k a : ℕ) (ha : a ∈ Icc 1 K) :
    padicNorm p (res 1 ((b : ℚ)⁻¹) K k a * ((b : ℚ)⁻¹) ^ a) ≤
      padicNorm p (b : ℚ) ^ (-qpos ((K : ℤ) - k)) := by
  set ρ := padicNorm p (b : ℚ) with hρ
  have hρ0 : 0 < ρ := rho_pos hb hpb
  set m := ∑ c ∈ (Icc 1 K).erase a, 2 * min a c with hm
  have hsum : m + a * (a + 1) = 2 * a * K := sum_min K a ha
  have hval : padicNorm p (res 1 ((b : ℚ)⁻¹) K k a * ((b : ℚ)⁻¹) ^ a) =
      ρ ^ ((2 * a * k : ℕ) - (m : ℤ) - a) := by
    rw [res, padicNorm.mul, padicNorm.div, derivF_norm hb hpb K a ha]
    simp only [pn_pow, pn_inv, node_eq, ← hρ, ← hm]
    rw [sub_eq_add_neg, sub_eq_add_neg, zpow_add₀ hρ0.ne', zpow_add₀ hρ0.ne', zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast, zpow_natCast, ← pow_mul, inv_pow, div_eq_mul_inv]
  rw [hval]
  apply zpow_le_zpow_right_of_le_one₀ hρ0 rho_le_one
  have hsumZ : (m : ℤ) + a * (a + 1) = 2 * a * K := by exact_mod_cast hsum
  unfold qpos
  push_cast
  rcases le_total ((K : ℤ) - k) 0 with h | h
  · rw [max_eq_right h]
    have ha1 : (0 : ℤ) ≤ a := by positivity
    nlinarith
  · rw [max_eq_left h]
    nlinarith [sq_nonneg ((a : ℤ) - (K - k))]

end Residues

/-! ### Integrality of the polynomial part -/

/-- `F_K` over `ℤ` at `τ = 1/b`. -/
noncomputable def Fz (b K : ℕ) : ℤ[X] := ∏ a ∈ Icc 1 K, (X - C ((b : ℤ) ^ (2 * a)))

theorem Fz_monic (K : ℕ) : (Fz b K).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem F_eq_map (K : ℕ) : F 1 ((b : ℚ)⁻¹) K = (Fz b K).map (Int.castRingHom ℚ) := by
  simp [F, Fz, Polynomial.map_prod, node_eq]

theorem Lpoly_norm (hb : 2 ≤ b) (hpb : p ∣ b) (K k : ℕ) :
    padicNorm p (Lpoly 1 1 c₃ c₁ ((b : ℚ)⁻¹) (X ^ k /ₘ F 1 ((b : ℚ)⁻¹) K)) ≤ 1 := by
  have hX : (X ^ k : ℚ[X]) = (X ^ k : ℤ[X]).map (Int.castRingHom ℚ) := by simp
  rw [F_eq_map, hX, ← Polynomial.map_divByMonic _ (Fz_monic K), Lpoly]
  refine padicNorm.sum_le' (fun j _ => ?_) zero_le_one
  rw [coeff_map, padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (pn_intCast_le _)).trans (nu_norm c₃ c₁ hb hpb j)

/-! ### The matrix entries -/

section Entries

variable (hb : 2 ≤ b) (hpb : p ∣ b)
include hb hpb

theorem mLin_norm (K k : ℕ) :
    padicNorm p (mLin 1 1 ((b : ℚ)⁻¹) K k) ≤ padicNorm p (b : ℚ) ^ (-qpos ((K : ℤ) - k)) := by
  have hρ0 := rho_pos hb hpb
  simp only [mLin, wrho, one_mul, Int.cast_one, padicNorm.neg]
  exact padicNorm.sum_le' (fun a ha => res_norm hb hpb K k a ha) (zpow_nonneg hρ0.le _)

theorem mConst_norm (K k : ℕ) :
    padicNorm p (mConst 1 1 c₃ c₁ ((b : ℚ)⁻¹) K k) ≤ padicNorm p (b : ℚ) ^ (-qpos ((K : ℤ) - k)) := by
  have hρ0 := rho_pos hb hpb
  have h1 : (1 : ℚ) ≤ padicNorm p (b : ℚ) ^ (-qpos ((K : ℤ) - k)) :=
    one_le_zpow_of_nonpos₀ hρ0 rho_le_one (neg_nonpos.mpr (qpos_nonneg _))
  simp only [mConst, wrho, one_mul, Int.cast_one]
  refine padicNorm.nonarchimedean.trans (max_le ((Lpoly_norm c₃ c₁ hb hpb K k).trans h1) ?_)
  refine padicNorm.sum_le' (fun a ha => ?_) (zpow_nonneg hρ0.le _)
  rw [padicNorm.mul]
  exact mul_le_of_le_one_right (padicNorm.nonneg _) (S_norm c₃ c₁ hb hpb a) |>.trans
    (res_norm hb hpb K k a ha)

end Entries

end LucasB.BAdic
