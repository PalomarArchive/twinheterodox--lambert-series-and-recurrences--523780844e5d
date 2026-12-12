module

public import QChi3.Denom.Generic
public import LambertAlgebraic.Series

@[expose] public section
noncomputable section
namespace SignedSquares
open Polynomial QChi3.Denom Finset
open LambertAlgebraic (norm_base inv_small)
variable {z : ℂ}

def xi (b : ℝ) := ∑' n : ℕ, ((n:ℝ)+1) / (b^(n+1)+1+(b^(n+1))⁻¹)
def Z (z : ℂ) := ∑' j, nu z j

theorem nu_eq (hz : 1 < ‖z‖) (j : ℕ) :
    nu z j = (j:ℂ) * (z⁻¹)^j * (1-(z⁻¹)^j) / (1-(z⁻¹)^(3*j)) := by
  by_cases hj : j = 0
  · simp [hj,nu]
  have h := norm_base hz
  have ht := LambertAlgebraic.no_root hz (Nat.pos_of_ne_zero hj)
  rw [nu,pow_mul' z 2 j,inv_pow,inv_pow,pow_mul' z 3 j]
  rw [show 1-((z^j) ^ 3)⁻¹ = (z^j-1)*((z^j)^2+z^j+1)/(z^j)^3 by field_simp; ring]
  have ht'' := sub_ne_zero.mpr ht
  rw [div_div_eq_mul_div]
  field_simp

theorem norm_nu_le (hz : 1 < ‖z‖) (j : ℕ) :
    ‖nu z j‖ ≤ (j:ℝ)^1 * ‖z⁻¹‖^j * 2 / (1-‖z⁻¹‖) := by
  by_cases hj : j = 0
  · simp [hj,nu]
  rw [nu_eq hz,norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,pow_one]
  have hh := inv_small hz
  have ht := norm_sub_norm_le (1:ℂ) ((z⁻¹)^(3*j))
  rw [norm_one,norm_pow] at ht
  have hl := le_trans (sub_le_sub_left (pow_le_of_le_one (norm_nonneg _) hh.le
    (show 3*j ≠ 0 by omega)) 1) ht
  have hp : ‖1-z⁻¹^j‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_pow]
    linarith [pow_le_one₀ (norm_nonneg _) hh.le (n := j)]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hp (by positivity))
    (sub_pos.mpr hh) hl

theorem nu_summable (hz : 1 < ‖z‖) : Summable (nu z) := by
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖‖z⁻¹‖‖ < 1 by simpa using inv_small hz)).mul_right 2).div_const (1-‖z⁻¹‖)
  exact Summable.of_norm_bounded hs (norm_nu_le hz)

theorem norm_summable (hz : 1 < ‖z‖) : Summable fun l ↦ ‖nu z l‖ := (nu_summable hz).norm

theorem real_eq (b : ℝ) (hb : 1 < b) : Z (b:ℂ) = (xi b : ℂ) := by
  have hz : 1 < ‖(b:ℂ)‖ := by simpa [Real.norm_eq_abs,abs_of_pos (show 0 < b by linarith)] using hb
  rw [Z,(nu_summable hz).tsum_eq_zero_add,show nu (b:ℂ) 0 = 0 by simp [nu],zero_add,xi,Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  have hp := norm_base hz
  simp only [nu,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast,
    Complex.ofReal_pow,Complex.ofReal_inv,Nat.cast_add,Nat.cast_one,pow_mul' (b:ℂ) 2]
  rw [show (b:ℂ)^(n+1)+1+((b:ℂ)^(n+1))⁻¹ =
    (((b:ℂ)^(n+1))^2+(b:ℂ)^(n+1)+1)/(b:ℂ)^(n+1) by field_simp,div_div_eq_mul_div]

end SignedSquares
