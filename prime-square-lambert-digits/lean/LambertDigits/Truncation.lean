module

public import LambertDigits.Periods

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory SparseLambert

theorem entry_estimate (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (N d : ℕ) (hn : 0 < N) :
    ∑ n ∈ range N, |term b a n d| ≤ 2*N*weight a d := by
  by_cases hd : d=0
  · simp [hd,term,kernel_zero,weight]
  simp_rw [term_abs b a _ _ hb]
  rw [← mul_sum,← mul_sum,mul_comm (2*(N:ℝ))]
  exact mul_le_mul_of_nonneg_left (initial b d N hb (by omega) hn) (mass_pos _ _)

theorem approximate (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (N J : ℕ) (hn : 0 < N) :
    (∑ n ∈ range N, dist (orbit b a n) (finitePhase b a J n : UnitAddCircle)) ≤
      2*N*∑' d, weight a (d+J) := by
  let F := fun n d => |term b a n (d+J)|
  have hf : ∀ n ∈ range N, Summable (F n) := fun n _ =>
    ((summable_nat_add_iff J).mpr (convergence b a hb ha n)).abs
  have h : ∀ n ∈ range N, dist (orbit b a n) (finitePhase b a J n : UnitAddCircle) ≤
      ∑' d, F n d := by
    intro n hmem
    rw [orbit_series b a hb ha]
    apply (distance ..).trans
    rw [series,← (convergence b a hb ha n).sum_add_tsum_nat_add J,
      show finitePhase b a J n = ∑ d ∈ range J, term b a n d from rfl,
      add_sub_cancel_left,← Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (f:=fun d => term b a n (d+J)) (by simp only [Real.norm_eq_abs];exact hf n hmem)
  apply (sum_le_sum h).trans
  rw [← Summable.tsum_finsetSum hf,← tsum_mul_left]
  exact (summable_sum hf).tsum_le_tsum (fun d => entry_estimate _ _ hb N _ hn)
    (((summable_nat_add_iff J).mpr ha).mul_left _)

theorem test_error (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (N J : ℕ) (hn : 0 < N) (f : UnitAddCircle → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hf : ∀ x y, dist (f x) (f y) ≤ L * dist x y) :
    dist (average N (fun n => f (orbit b a n)))
      (average N (fun n => f (finitePhase b a J n : UnitAddCircle))) ≤
        2*L*∑' d, weight a (d+J) := by
  rw [average,average,Real.dist_eq,← sub_div,← sum_sub_distrib,abs_div,
    abs_of_pos (by positivity : (0:ℝ)<N)]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<N)).mpr
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ n ∈ range N, L * dist (orbit b a n) (finitePhase b a J n : UnitAddCircle) := by
      exact sum_le_sum (fun n _ => (Real.dist_eq ..).symm.le.trans (hf _ _))
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (approximate _ _ hb ha N J hn) hL).trans
      exact le_of_eq (by ring)

end LambertDigits
