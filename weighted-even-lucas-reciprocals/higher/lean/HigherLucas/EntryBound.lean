module

public import HigherLucas.DivisorBound

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Real Polynomial

variable {b : ℝ} {k A r i : ℕ}

lemma unit_gap (h : Base b) {a : ℤ} (ha : a ≠ 0) :
    |1/(1-b^a)| ≤ 2 := by
  have hs : 1/2 ≤ |1-b^a| := by
    rcases lt_or_gt_of_ne ha with hl|hl
    · have hp : b^a ≤ b⁻¹ := by
        rw [←zpow_neg_one]
        exact zpow_le_zpow_right₀ h.lt.le (by omega)
      have hq : b⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; gcongr; linarith [h.large]
      exact le_trans (by linarith : 1/2 ≤ 1-b^a) (le_abs_self _)
    · have hp : b ≤ b^a := by
        simpa using zpow_le_zpow_right₀ h.lt.le (show (1:ℤ) ≤ a by omega)
      exact le_trans (by linarith [h.large] : 1/2 ≤ -(1-b^a)) (neg_le_abs _)
  rw [abs_div,abs_one,div_le_iff₀ (by linarith : 0 < |1-b^a|)]
  linarith

def factorLog (A : ℕ) := (A:ℝ) * (log A + A * log 2)

lemma factor_nonneg (hA : 0 < A) : 0 ≤ factorLog A := by
  have h₁ := log_nonneg (by exact_mod_cast hA : (1:ℝ) ≤ A)
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  unfold factorLog
  positivity

lemma geom_bound (hA : 0 < A) {z : ℝ} (hz : |z| ≤ 2) :
    Limits (geom A z ^ A) (factorLog A) := by
  have hu : Limits (C z * X) (log 2) := by
    have h₁ : Limits (C z) (log 2) := Limits.scalar _ (by rw [exp_log (by norm_num)];exact hz)
    simpa using h₁.mul Limits.var
  have ht := Limits.sum (range A) (fun i ↦ (C z * X)^i) (x:=A*log 2) (by simpa) (by
    intro i hi
    exact (hu.pow i).mono (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (mem_range.mp hi).le) (log_nonneg (by norm_num))))
  rw [card_range] at ht
  exact ht.pow A

def entryRate (b : ℝ) (A r : ℕ) :=
  (2*r+6:ℝ)*log b + (A+8*r:ℝ)*log 2 + 2*factorLog A

def entryOffset (b : ℝ) (A : ℕ) := A*log b + 3*log 2 + A*log 16

def entryCap (b : ℝ) (k A r : ℕ) :=
  (4*(r:ℝ)^2-A)*k^2*log b + entryRate b A r*k + entryOffset b A

lemma analytic_bound (h : Base b) (hA : 0 < A) (k r i : ℕ) :
    Limits (analyticPart b k A r i)
      (exponent k A r i*log b + (k*A+3+8*k*r:ℝ)*log 2 + 2*k*factorLog A) := by
  apply (top_bound h k A r i).mul
  apply (Limits.prod ((range (2*k)).erase i) (fun j ↦ geom A (localRatio b k i j)^A)
    (fun _ ↦ factorLog A) (by
      intro j hj
      rw [localRatio_eq h.pos.ne']
      exact geom_bound hA (unit_gap h (by have := (mem_erase.mp hj).1; omega)))).mono
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (factor_nonneg hA)
  exact_mod_cast ((card_le_card (erase_subset i (range (2*k)))).trans_eq (card_range _))

theorem entry_bound (h : Base b) (hk : 2 ≤ k) (hr : 2*r < A) (hi : i < 2*k) (s : ℕ) :
    |entry b k A r i s| ≤ exp (entryCap b k A r) := by
  have H := analytic_bound h (show 0 < A by omega) k r i
  rw [entry_eq,abs_mul,abs_pow]
  apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (divisor_bound h hi) A)
    (H.coeff _) (abs_nonneg _) (by positivity)).trans
  rw [← exp_nat_mul,←exp_add,exp_le_exp,entryCap,entryRate,entryOffset]
  linarith only [mul_le_mul_of_nonneg_right (exponent_le hk hr hi) (log_pos h.lt).le]

end HigherLucas
