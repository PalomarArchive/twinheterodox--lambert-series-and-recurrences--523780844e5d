module

public import SignedSquares.Series

@[expose] public section
noncomputable section
namespace SignedSquares
open Polynomial QChi3.Denom Finset
variable {z : ℂ}

open LambertAlgebraic (norm_base inv_small no_root)

/-- Divided tail of the generating series, after removing the first i terms. -/
def tail (z : ℂ) (i a : ℕ) : ℂ := ∑' l : ℕ, nu z (i+l) * (z⁻¹^a)^l

theorem tail_summable (hz : 1 < ‖z‖) (i a : ℕ) :
    Summable fun l : ℕ ↦ nu z (i+l) * (z⁻¹^a)^l := by
  have h : Summable fun l ↦ ‖nu z (i+l)‖ := by
    simpa [add_comm] using (summable_nat_add_iff i).mpr (norm_summable hz)
  apply Summable.of_norm_bounded h
  intro l
  rw [norm_mul,norm_pow,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (inv_small hz).le))

theorem tail_step (hz : 1 < ‖z‖) (i a : ℕ) :
    tail z i a = nu z i + z⁻¹^a * tail z (i+1) a := by
  rw [tail,(tail_summable hz i a).tsum_eq_zero_add,tail,← tsum_mul_left]
  simp only [add_zero,pow_zero,mul_one]
  congr 1
  exact tsum_congr fun l ↦ by rw [show i+(l+1)=i+1+l by omega,pow_succ];ring

theorem diff_term (hz : 1 < ‖z‖) (a l : ℕ) :
    nu z l * (z⁻¹^a)^l - nu z l * (z⁻¹^(a+3))^l =
      (l:ℂ) * (z⁻¹^(a+1))^l - (l:ℂ) * (z⁻¹^(a+2))^l := by
  by_cases hl : l = 0
  · simp [hl,nu]
  have he : 1-(z⁻¹)^(3*l) ≠ 0 := by
    have hs : ‖(z⁻¹)^(3*l)‖ < 1 := by
      rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (inv_small hz) (by omega)
    intro h
    simp [← sub_eq_zero.mp h] at hs
  rw [nu_eq hz l,pow_add z⁻¹ a 3,pow_add z⁻¹ a 1,pow_add z⁻¹ a 2,mul_pow,mul_pow,mul_pow,
    ← pow_mul z⁻¹ 3 l,pow_one,← pow_mul z⁻¹ 2 l,pow_mul' z⁻¹ 2 l]
  rw [← mul_sub,show (z⁻¹^a)^l - (z⁻¹^a)^l*z⁻¹^(3*l) =
      (1-z⁻¹^(3*l))*(z⁻¹^a)^l by ring,← mul_assoc,div_mul_cancel₀ _ he]
  ring

theorem next_S (z : ℂ) (a : ℕ) :
    S z (3*(a+1)) = S z (3*a) + g2 (z^(3*a+1)) - g2 (z^(3*a+2)) := by
  rw [show 3*(a+1) = 3*a+1+1+1 by omega,S,sum_Icc_succ_top (by omega : 1 ≤ 3*a+1+1+1),
    sum_Icc_succ_top (by omega : 1 ≤ 3*a+1+1),sum_Icc_succ_top (by omega : 1 ≤ 3*a+1), S]
  simp [QChi3.chi,show (3*a+1+1+1)%3 = 0 by omega,
    show (3*a+1+1)%3 = 2 by omega,show (3*a+1)%3 = 1 by omega,sub_eq_add_neg]

theorem euler_sum (hz : 1 < ‖z‖) {m : ℕ} (hm : 0 < m) :
    HasSum (fun l : ℕ ↦ (l:ℂ) * (z⁻¹^m)^l) (g2 (z^m)) := by
  have hv : ‖z⁻¹^m‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (inv_small hz) hm.ne'
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1 hv
  simp only [pow_one] at hs
  convert hs.hasSum using 1
  rw [tsum_coe_mul_geometric_of_norm_lt_one hv]
  have hb := norm_base hz
  have he : 1-(z^m)⁻¹ = -(1-z^m)/z^m := by field_simp;ring
  rw [inv_pow,he,g2]
  field_simp

theorem tail_zero (hz : 1 < ‖z‖) (a : ℕ) :
    tail z 0 (3*a) = Z z - S z (3*a) := by
  induction a with
  | zero => simp [tail,S,Z]
  | succ a ih =>
    have hd : tail z 0 (3*a) - tail z 0 (3*a+3) =
        g2 (z^(3*a+1)) - g2 (z^(3*a+2)) := by
      rw [tail,tail,← (tail_summable hz 0 _).tsum_sub (tail_summable hz 0 _)]
      simp only [zero_add,diff_term hz]
      exact ((euler_sum hz (show 0 < 3*a+1 by omega)).sub
        (euler_sum hz (show 0 < 3*a+2 by omega))).tsum_eq
    rw [ih] at hd
    rw [next_S,show 3*(a+1)=3*a+3 by omega]
    linear_combination -hd

end SignedSquares
