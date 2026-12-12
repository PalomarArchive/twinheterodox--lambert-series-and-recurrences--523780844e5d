module

public import QChi3.Statements
public import QZeta3.CyclotomicBounds

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

-- Pattern of telaviv/lucas-b-irrationality, LucasB/Cost/Cyclo.lean (`log_aeval_le`); the per-factor bound is
-- `QZeta3.cyclotomic_error_bound` (uplift-universal's QZeta3/CyclotomicBounds.lean, Apache-2.0), used unchanged.

/-!
# `log C_K(b) ≤ (log b) ∑_d φ(d) Ē(d) + 2 ∑_d Ē(d)` ([P] §6.1, "Cost of `C_K(b)`")

`|log Φ_d(b) − φ(d) log b| ≤ 2` (Möbius inversion of `∑_{a ∣ n} log Φ_a(b) = log(bⁿ − 1)`; [P] has `1.25`).
-/

open Polynomial Finset

namespace QChi3.Cost

theorem Phi_eq_qzeta (b d : ℕ) : QChi3.Phi b d = QZeta3.Phi b d := rfl

theorem Phi_real_pos {b : ℕ} (hb : 2 ≤ b) (d : ℕ) : (0 : ℝ) < (QChi3.Phi b d : ℝ) := by
  have he : (QChi3.Phi b d : ℝ) = (cyclotomic d ℝ).eval (b : ℝ) := by
    simpa [QChi3.Phi] using (cyclotomic.eval_apply (b : ℤ) d (Int.castRingHom ℝ)).symm
  rw [he]
  exact cyclotomic_pos' d (by exact_mod_cast (show 1 < b by omega))

theorem log_Phi_le {b : ℕ} (hb : 2 ≤ b) {d : ℕ} (hd : 0 < d) :
    Real.log (QChi3.Phi b d : ℝ) ≤ (Nat.totient d : ℝ) * Real.log b + 2 := by
  have h := QZeta3.cyclotomic_error_bound hb d hd
  rw [← Phi_eq_qzeta] at h
  have := (abs_le.mp h).2
  linarith

theorem log_CK_le {b : ℕ} (hb : 2 ≤ b) (K M : ℕ) :
    Real.log (CK b K M : ℝ) ≤
      Real.log b * ∑ d ∈ Icc 1 (6 * K), (Ebar K M d : ℝ) * Nat.totient d +
        2 * ∑ d ∈ Icc 1 (6 * K), (Ebar K M d : ℝ) := by
  have hC : (CK b K M : ℝ) = ∏ d ∈ Icc 1 (6 * K), ((QChi3.Phi b d : ℝ)) ^ Ebar K M d := by
    unfold CK; push_cast; rfl
  rw [hC, Real.log_prod (fun d _ => pow_ne_zero _ (Phi_real_pos hb d).ne'), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d hd => ?_
  rw [Real.log_pow]
  have h := log_Phi_le hb (mem_Icc.mp hd).1
  have h0 : (0 : ℝ) ≤ Ebar K M d := by positivity
  calc (Ebar K M d : ℝ) * Real.log (QChi3.Phi b d : ℝ) ≤
      (Ebar K M d : ℝ) * ((Nat.totient d : ℝ) * Real.log b + 2) := mul_le_mul_of_nonneg_left h h0
    _ = _ := by ring

end QChi3.Cost
