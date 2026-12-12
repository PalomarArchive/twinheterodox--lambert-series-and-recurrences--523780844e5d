module

/- Adapted from LucasInd at 56f890cf97e2e2a2e260929cf6ce8d6b90476014.
   Ported to Lean 4.36 for the odd-index Lambert argument. See LICENSE and NOTICE. -/
public import LucasInd.Statements

@[expose] public section

open Polynomial Finset Filter Topology

namespace LucasInd

/-! ### Degree and nonvanishing of `C_K` -/

theorem natDegree_Delta_le {𝕜 : Type*} [Field 𝕜] (ε δ c₃ c₁ : ℤ) (τ : 𝕜) (K : ℕ) :
    (Delta ε δ c₃ c₁ τ K).natDegree ≤ K := by
  unfold Delta
  simpa [Fintype.card_fin] using
    Polynomial.natDegree_det_X_add_C_le (hankelLin ε δ τ K) (hankelConst ε δ c₃ c₁ τ K)

theorem pow_ne_one_of_abs_ne_one {τ : ℝ} (h : |τ| ≠ 1) : ∀ m : ℕ, 0 < m → τ ^ m ≠ 1 := by
  intro m hm hτ
  apply h
  have : |τ| ^ m = 1 := by rw [← abs_pow, hτ, abs_one]
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg τ) hm.ne').mp this

theorem bK_lower (K : ℕ) : (2 : ℝ) / 9 * ((K : ℝ) ^ 3 - K) ≤ 2 * (bK K : ℝ) := by
  have haj : ∀ j : ℕ, j * (j + 1) ≤ 6 * aj j := by
    intro j
    induction j with
    | zero => simp [aj]
    | succ j ih =>
      have : aj (j + 1) = aj j + (j + 1 + 2) / 3 := by
        unfold aj; rw [Finset.sum_Icc_succ_top (by omega)]
      rw [this]
      have : 3 * ((j + 1 + 2) / 3) ≥ j + 1 := by omega
      nlinarith
  have hsum : ∀ K : ℕ, (K : ℝ) ^ 3 - K = 3 * ∑ j ∈ range K, ((j : ℝ) * (j + 1)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih]; push_cast; ring
  rw [hsum]
  unfold bK
  push_cast
  rw [show (2 : ℝ) / 9 * (3 * ∑ j ∈ range K, (j : ℝ) * (j + 1)) =
      ∑ j ∈ range K, 2 / 9 * (3 * ((j : ℝ) * (j + 1))) by rw [Finset.mul_sum, Finset.mul_sum]]
  refine le_trans (Finset.sum_le_sum (g := fun i => 2 * (2 * (aj i : ℝ))) ?_)
    (le_of_eq (by rw [Finset.mul_sum, Finset.mul_sum]))
  intro j _
  have := haj j
  have hR : ((j : ℝ) * (j + 1)) ≤ 6 * (aj j : ℝ) := by exact_mod_cast this
  nlinarith

/-- Eventually `C (1 + log K)² + M < ε K`. -/
theorem eventually_log_sq_lt (C M ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, C * (1 + Real.log K) ^ 2 + M < ε * K := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 2 / (1 * x + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h2 : Tendsto (fun x : ℝ => Real.log x ^ 1 / (1 * x + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h3 : Tendsto (fun x : ℝ => (|C| + |M| + 1) * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (|C| + |M| + 1)
  have hsum : Tendsto (fun x : ℝ => |C| * (Real.log x ^ 2 / (1 * x + 0)) +
      2 * |C| * (Real.log x ^ 1 / (1 * x + 0)) + (|C| + |M| + 1) * x⁻¹) atTop (𝓝 0) := by
    simpa using ((h1.const_mul |C|).add (h2.const_mul (2 * |C|))).add h3
  have hev := (hsum.eventually (gt_mem_nhds hε)).and
    ((eventually_ge_atTop (1 : ℝ)))
  have hevN := tendsto_natCast_atTop_atTop.eventually hev
  filter_upwards [hevN] with K ⟨hK, hK1⟩
  have hKpos : (0 : ℝ) < K := by linarith
  have hlog : 0 ≤ Real.log K := Real.log_nonneg hK1
  simp only [one_mul, add_zero, pow_one] at hK
  have key : |C| * (1 + Real.log K) ^ 2 + |M| <
      ε * K := by
    have := (mul_lt_mul_iff_of_pos_right hKpos).mpr hK
    have e : (|C| * (Real.log K ^ 2 / K) + 2 * |C| * (Real.log K / K) +
        (|C| + |M| + 1) * (K : ℝ)⁻¹) * K =
        |C| * (1 + Real.log K) ^ 2 + |M| + 1 := by
      field_simp; ring
    rw [e] at this; linarith
  have hC : C * (1 + Real.log K) ^ 2 ≤ |C| * (1 + Real.log K) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  linarith [le_abs_self M]


end LucasInd
