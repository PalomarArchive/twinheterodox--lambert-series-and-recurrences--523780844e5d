module

public import ReciprocalMass.Far

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real Filter Scale
open scoped Classical Topology

def kernel (i : ℕ) : ℝ := ((↑(i+1:ℕ):ℝ)+1)^3 * rho^(i+1)
def totalKernel := ∑' i, kernel i

theorem kernel_nn (i : ℕ) : 0 ≤ kernel i := by
  have := rho_pos
  unfold kernel
  positivity

theorem summable_shift {q : ℝ} (hq : 0 < q) (h : ‖q‖ < 1) :
    Summable (fun j : ℕ => ((j:ℝ)+1)^3*q^j) := by
  have h₁ := (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^3*q^n) 1).mpr (summable_pow_mul_geometric_of_norm_lt_one 3 h)
  apply (h₁.mul_right q⁻¹).congr
  intro i
  simp only [Nat.cast_add,Nat.cast_one,pow_succ q i,mul_assoc,mul_inv_cancel₀ hq.ne',mul_one]

theorem kernel_sum : Summable kernel := by
  have h : ‖rho‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos rho_pos]; exact rho_lt
  exact (summable_nat_add_iff 1).mpr (summable_shift rho_pos h)

theorem totalKernel_nn : 0 ≤ totalKernel := tsum_nonneg kernel_nn

theorem digit_rate {b : ℕ} (h : 2 ≤ b) (j : ℕ) :
    (1:ℝ) / b^j ≤ exp (-(j:ℝ)/2) * rho^j := by
  have h₁ : (2:ℝ) ≤ b := by exact_mod_cast h
  refine (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^j)
    (pow_le_pow_left₀ (by norm_num) h₁ j)).trans_eq ?_
  rw [rho,div_pow,← mul_div_assoc,← exp_nat_mul,← exp_add,
    show -(j:ℝ)/2 + j*(1/2) = 0 by ring,exp_zero]

namespace Reading
variable (A : Reading) {b j i C : ℕ}

theorem δnn : 0 ≤ A.δ := A.rpos.trans A.rlow

theorem budget_loss (ha : ∀ d, |A.coeff d| ≤ C) (hH : 10*A.t ≤ A.H)
    (hP : A.P * exp (-(A.J:ℝ)/4) ≤ A.δ) (hj : 0 < j) :
    A.count A.site (A.loss j) * exp (-(j:ℝ)/2) ≤
      C * (A.base * (40*cap A.C j*A.δ)) := by
  have h₁ := A.base_pos
  have h₂ := A.cap_ge j
  have hp := A.power
  have ht := A.δnn
  by_cases he : j ≤ A.J
  · refine (mul_le_mul_of_nonneg_right (A.loss_early ha (mem_Icc.mpr ⟨hj,he⟩))
      (exp_pos _).le).trans ?_
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by
      linarith [Nat.cast_nonneg (α := ℝ) j]))
  have h₃ : (A.J:ℝ) ≤ j := by exact_mod_cast (le_of_not_ge he)
  have h₄ : 0 ≤ cap A.C j := zero_le_one.trans h₂
  by_cases hl : j ≤ A.H
  · refine (mul_le_mul_of_nonneg_right (A.loss_late ha (mem_Icc.mpr ⟨hj,hl⟩)
      (lt_of_not_ge he)) (exp_pos _).le).trans ?_
    have he' : exp (A.J/5)*exp (-(j:ℝ)/2) ≤ exp (-(A.J:ℝ)/4) := by
      rw [← exp_add,exp_le_exp]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have h := (mul_le_mul_of_nonneg_left he' (zero_le_one.trans hp)).trans hP
    exact le_trans (by apply le_of_eq; ring)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num : (20:ℝ) ≤ 40) h₄) h
          (by positivity) (by positivity)) h₁.le) (by positivity : 0 ≤ (C:ℝ)))
  refine (mul_le_mul_of_nonneg_right (A.loss_far ha (lt_of_not_ge hl))
    (exp_pos _).le).trans ?_
  have h₅ : (A.H:ℝ) ≤ j := by exact_mod_cast le_of_not_ge hl
  have he' : exp (2*A.t)*exp (-(j:ℝ)/2) ≤ exp (-(A.J:ℝ)/4) := by
    rw [← exp_add,exp_le_exp]
    linarith [A.tpos]
  have h := he'.trans ((le_mul_of_one_le_left (exp_pos _).le hp).trans hP)
  exact le_trans (by apply le_of_eq; ring)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 40) h₄) h
        (by positivity) (by positivity)) h₁.le) (by positivity : 0 ≤ (C:ℝ)))

def difference (b n i : ℕ) :=
  (contribution A.coeff (n+(i+1)):ℝ) / (b:ℝ)^(i+1) -
  (contribution A.coeff (A.target (i+1)):ℝ) / (b:ℝ)^(i+1)

theorem weighted (hb : 2 ≤ b) (ha : ∀ d, |A.coeff d| ≤ C) (hH : 10*A.t ≤ A.H)
    (hP : A.P * exp (-(A.J:ℝ)/4) ≤ A.δ) (i : ℕ) :
    A.count A.site (fun n => |A.difference b n i|) ≤
      A.base * (40 * C * A.C * A.δ) * kernel i := by
  have he : A.count A.site (fun n => |A.difference b n i|) =
      A.count A.site (A.loss (i+1)) * (1/(b:ℝ)^(i+1)) := by
    simp only [Window.count,difference,← sub_div,abs_div,abs_of_nonneg
      (show 0 ≤ (b:ℝ)^(i+1) by positivity),mul_one,← mul_div_assoc, sum_div,loss]
  rw [he]
  have hn : 0 ≤ A.count A.site (A.loss (i+1)) :=
    sum_nonneg fun _ _ => mul_nonneg (mark_nn _) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left (digit_rate hb _) hn).trans ?_
  rw [← mul_assoc]
  have := rho_pos
  refine (mul_le_mul_of_nonneg_right (A.budget_loss ha hH hP (Nat.succ_pos i))
    (by positivity)).trans_eq ?_
  unfold kernel cap
  ring

end Reading
end ReciprocalMass.Sieve
