module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
-- Adapted from LucasU (telaviv/lucas-zeta3-irrationality) LucasU/Cost/Cyclo.lean (and its attribution: uplift-universal-inc/qzeta_3-irrationality,
-- lean/QZeta3/CyclotomicBounds.lean, Apache-2.0, Lean formalisation by F. Solomon Admasu).
-- Changes: one integer point `b ≥ 2` instead of the pair `t`, `ε/t`.
public import LucasB.Defs
public import LucasInd.Cost.Cyclo

@[expose] public section

/-!
# `log Φ_d(b) ≤ φ(d) log b + 3` and `log C_K(b) = ∑_d b_{K,d} log Φ_d(b)` ([P] Prop 6.5(ii), first step)

`∑_{a ∣ n} log|Φ_a(b)| = log(bⁿ − 1) = n log b + log(1 − b⁻ⁿ)` and `|log(1 − b⁻ⁿ)| ≤ 3·2⁻ⁿ`; Möbius inversion
gives `|log|Φ_d(b)| − φ(d) log b| ≤ ∑_{a ≥ 1} 3·2⁻ᵃ = 3`.  ([P] has `1.25`; any constant suffices.)
-/

open Polynomial Finset
open scoped ArithmeticFunction.Moebius

namespace LucasB.Cost

open LucasInd

theorem b_not_root {b : ℕ} (hb : 2 ≤ b) : ∀ m : ℕ, 0 < m → (b : ℝ) ^ m ≠ 1 := by
  apply pow_ne_one_of_abs_ne_one
  have : (2 : ℝ) ≤ b := by exact_mod_cast hb
  rw [abs_of_pos (by linarith)]; linarith

/-- `F(a) = log|Φ_a(b)| − φ(a) log b`. -/
noncomputable def cycErrB (b : ℕ) (a : ℕ) : ℝ :=
  Real.log |(cyclotomic a ℝ).eval (b : ℝ)| - (Nat.totient a : ℝ) * Real.log b

theorem sum_cycErrB {b : ℕ} (hb : 2 ≤ b) {n : ℕ} (hn : 0 < n) :
    ∑ a ∈ n.divisors, cycErrB b a = Real.log (|1 - ((b : ℝ)⁻¹) ^ n|) := by
  unfold cycErrB
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, LucasInd.Cost.sum_log_cyc (b_not_root hb) hn]
  have hs : (∑ d ∈ n.divisors, (Nat.totient d : ℝ)) = n := by exact_mod_cast Nat.sum_totient n
  rw [hs]
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have e : (b : ℝ) ^ n - 1 = (b : ℝ) ^ n * (1 - ((b : ℝ)⁻¹) ^ n) := by
    rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hb0.ne', one_pow]
  have hne : 1 - ((b : ℝ)⁻¹) ^ n ≠ 0 := by
    have h1 : ((b : ℝ)⁻¹) ^ n < 1 := pow_lt_one₀ (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith)) hn.ne'
    linarith
  rw [e, abs_mul, Real.log_mul (by positivity) (abs_ne_zero.mpr hne), abs_of_pos (by positivity),
    Real.log_pow]
  ring

theorem abs_cycErrB_le {b : ℕ} (hb : 2 ≤ b) {d : ℕ} (hd : 0 < d) : |cycErrB b d| ≤ 3 := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hinv : (b : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hinv0 : (0 : ℝ) ≤ (b : ℝ)⁻¹ := by positivity
  have hm := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp
    (fun n hn => sum_cycErrB hb hn)) d hd
  rw [← hm, Nat.sum_divisorsAntidiagonal' (fun a c => (μ a : ℝ) * Real.log (|1 - ((b : ℝ)⁻¹) ^ c|))]
  calc |∑ a ∈ d.divisors, (μ (d / a) : ℝ) * Real.log (|1 - ((b : ℝ)⁻¹) ^ a|)|
      ≤ ∑ a ∈ d.divisors, |(μ (d / a) : ℝ) * Real.log (|1 - ((b : ℝ)⁻¹) ^ a|)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ d.divisors, 3 * (1 / 2 : ℝ) ^ a := by
      apply Finset.sum_le_sum
      intro a ha
      have ha0 := Nat.pos_of_mem_divisors ha
      rw [abs_mul]
      have hmu : |(μ (d / a) : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d / a))
      have hpow : ((b : ℝ)⁻¹) ^ a ≤ (1 / 2 : ℝ) ^ a := pow_le_pow_left₀ hinv0 hinv a
      have hpow1 : (1 / 2 : ℝ) ^ a ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) ha0.ne'
      have hl := LucasInd.Cost.abs_log_one_sub_le (v := ((b : ℝ)⁻¹) ^ a)
        (by rw [abs_of_nonneg (by positivity)]; linarith)
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((b : ℝ)⁻¹) ^ a)] at hl
      calc _ ≤ 1 * |Real.log (|1 - ((b : ℝ)⁻¹) ^ a|)| := mul_le_mul_of_nonneg_right hmu (abs_nonneg _)
        _ ≤ _ := by linarith
    _ ≤ ∑ a ∈ Ico 1 (d + 1), 3 * (1 / 2 : ℝ) ^ a := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        exact Finset.mem_Ico.mpr ⟨Nat.pos_of_mem_divisors ha,
          Nat.lt_succ_of_le (Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors ha))⟩
      · intro a _ _; positivity
    _ ≤ 3 := by
      rw [← Finset.mul_sum]
      have := geom_sum_Ico_le_of_lt_one (m := 1) (n := d + 1) (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      norm_num at this ⊢
      linarith

theorem log_cyc_le {b : ℕ} (hb : 2 ≤ b) {d : ℕ} (hd : 0 < d) :
    Real.log ((cyclotomic d ℝ).eval (b : ℝ)) ≤ (Nat.totient d : ℝ) * Real.log b + 3 := by
  have := (abs_le.mp (abs_cycErrB_le hb hd)).2
  unfold cycErrB at this
  rw [← Real.log_abs]
  linarith

theorem aeval_CKnew (τ : ℝ) (K : ℕ) :
    aeval τ (CKnew K) = ∏ d ∈ Icc 1 (4 * K), ((cyclotomic d ℝ).eval τ) ^ bNew K d := by
  unfold CKnew
  rw [map_prod]
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [map_pow, aeval_def, ← eval_map, map_cyclotomic]

theorem log_aeval_CKnew {b : ℕ} (hb : 2 ≤ b) (K : ℕ) :
    Real.log (aeval (b : ℝ) (CKnew K)) =
      ∑ d ∈ Icc 1 (4 * K), (bNew K d : ℝ) * Real.log ((cyclotomic d ℝ).eval (b : ℝ)) := by
  rw [aeval_CKnew, Real.log_prod]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Real.log_pow]
  · intro d hd
    exact pow_ne_zero _ (LucasInd.Cost.cyc_eval_ne_zero (b_not_root hb) (mem_Icc.mp hd).1)

/-- `log C_K(b) ≤ (log b) ∑_d b_{K,d} φ(d) + 3 ∑_d b_{K,d}`. -/
theorem log_aeval_le {b : ℕ} (hb : 2 ≤ b) (K : ℕ) :
    Real.log (aeval (b : ℝ) (CKnew K)) ≤
      Real.log b * ∑ d ∈ Icc 1 (4 * K), (bNew K d : ℝ) * Nat.totient d +
        3 * ∑ d ∈ Icc 1 (4 * K), (bNew K d : ℝ) := by
  rw [log_aeval_CKnew hb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d hd => ?_
  have h := log_cyc_le hb (mem_Icc.mp hd).1
  have h0 : (0 : ℝ) ≤ bNew K d := by positivity
  calc (bNew K d : ℝ) * Real.log ((cyclotomic d ℝ).eval (b : ℝ)) ≤
      (bNew K d : ℝ) * ((Nat.totient d : ℝ) * Real.log b + 3) := mul_le_mul_of_nonneg_left h h0
    _ = _ := by ring

end LucasB.Cost
