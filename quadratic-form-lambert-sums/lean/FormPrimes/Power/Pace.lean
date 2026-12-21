module

public import FormPrimes.Power.CostControl

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular
open Real Filter

def searchRate (n : ℕ) : ℝ := 1/(10000000*n)
def pace (t Z : ℝ) := exp (t*log Z)

variable {t Z : ℝ} {n : ℕ}
theorem searchRate_pos (hn : 0 < n) : 0 < searchRate n := by unfold searchRate;positivity
theorem pace_yard (Z : ℝ) (n : ℕ) : pace (searchRate n) Z = yard Z n := by
  rw [pace,searchRate,yard,div_mul_eq_mul_div,one_mul]
theorem pace_rpow (t : ℝ) (hz : 0 < Z) : pace t Z = Z^t := by
  rw [pace,rpow_def_of_pos hz,mul_comm]
theorem pace_big (ht : 0 < t) : Tendsto (pace t) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_log_atTop.const_mul_atTop ht)
theorem yard_big (hn : 0 < n) : Tendsto (fun Z => yard Z n) atTop atTop := by
  simpa only [Function.comp_def,← pace_yard] using
    (show Tendsto (fun Z => pace (searchRate n) Z) atTop atTop from pace_big (searchRate_pos hn))

theorem slow (ht : 0 < t) (k : ℕ) :
    ∀ᶠ Z : ℝ in atTop, (log Z)^k ≤ pace t Z := by
  filter_upwards [tendsto_log_atTop.eventually (log_wins ht
    (show (0:ℝ) < 1 by norm_num) (k:ℝ)),eventually_gt_atTop (1:ℝ)] with Z hz hu
  have := log_pos hu
  rw [pace,← Real.log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  simpa only [Real.rpow_one] using hz.le

theorem root_cost (ht : 0 < t) :
    ∀ᶠ Z : ℝ in atTop, exp (512*√(log Z)) ≤ pace t Z := by
  filter_upwards [(tendsto_sqrt_atTop.comp tendsto_log_atTop).eventually
    (eventually_ge_atTop (512/t)),eventually_gt_atTop (1:ℝ)] with Z hz hu
  have hv : 512 ≤ √(log Z)*t := (div_le_iff₀ ht).mp hz
  rw [pace,exp_le_exp]
  calc
    _ ≤ √(log Z)*t*√(log Z) := mul_le_mul_of_nonneg_right hv (sqrt_nonneg _)
    _ = _ := by rw [mul_comm _ t,mul_assoc,← sq,sq_sqrt (log_pos hu).le]

theorem ceiling_yard (hn : 0 < n) :
    ∀ᶠ Z : ℝ in atTop, (⌈16*log Z⌉₊:ℝ) ≤ yard Z n := by
  filter_upwards [slow (searchRate_pos hn) 2,tendsto_log_atTop.eventually
    (eventually_ge_atTop (17:ℝ))] with Z h k
  rw [pace_yard] at h
  exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ 16*log Z)).le.trans (by nlinarith)

theorem ample_room (k : ℕ) : ∀ᶠ J : ℕ in atTop, (J:ℝ)^k ≤ room J := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (log_wins zero_lt_one
    (by norm_num : (0:ℝ)<1/2) (k:ℝ)),eventually_gt_atTop 0] with J h j
  rw [room,← Real.log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  rw [Real.sqrt_eq_rpow]
  simpa only [one_mul] using h.le
end Modular
end PowerClasses
