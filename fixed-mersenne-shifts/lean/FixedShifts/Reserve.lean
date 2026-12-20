module

public import FixedShifts.Radius
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace FixedShifts
open Finset

namespace Screen
open CoprimeSums.Sieve


theorem total (N : ℕ) :
    ∑ k ∈ range N, (1:ℝ)/2^(k+1) = 1-1/2^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ];ring

theorem select {Q : Finset ℕ} (P : ℕ → Finset ℕ)
    (N L : ℕ) (F : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
    (size : ∀ k, 0 < k → #(P k) ≤ 2^L)
    (avg : ∀ k, 0 < k → k ≤ N → ∀ x ∈ P k, ∑ t ∈ Q, (F k x t:ℝ) ≤ #Q*2^(A k)) :
    ∃ D ⊆ Q, 4 * #(Q \ D) ≤ #Q ∧
      ∀ t ∈ D, ∀ k, 0 < k → k ≤ N → ∀ x ∈ P k, F k x t ≤ 2^(A k + L + k + 2) := by
  let f := fun k x t => (F k x t:ℝ) / 2^(A k + L + k)
  have nn (k x t) : 0 ≤ f k x t := by unfold f; positivity
  let H := fun i t => ∑ x ∈ P (i+1), f (i+1) x t
  have hn (i t) : 0 ≤ H i t := sum_nonneg fun _ _ => nn _ _ _
  have step (i) (hi : i ∈ range N) :
      ∑ t ∈ Q, H i t ≤ (#Q:ℝ) * (1/2^(i+1)) := by
    unfold H f
    rw [sum_comm]
    simp_rw [← sum_div]
    rw [sum_div]
    let k := i+1
    have hk : 0 < k := Nat.succ_pos _
    refine (sum_le_sum (s:=P k) (fun x hx => div_le_div_of_nonneg_right
      (avg k hk (mem_range.mp hi) x hx) (by positivity : (0:ℝ) ≤ 2^(A k + L + k)))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have siz : (#(P k):ℝ) ≤ 2^L := by exact_mod_cast size k hk
    refine (mul_le_mul_of_nonneg_right siz (by positivity)).trans ?_
    rw [pow_add,pow_add]
    change _ ≤ (#Q:ℝ) * (1/2^k)
    exact le_of_eq (by field_simp)
  let score := fun t => ∑ i ∈ range N, H i t
  let D := Q.filter (fun t => score t ≤ 4)
  have bound : ∑ t ∈ Q, score t ≤ (#Q:ℝ) := by
    unfold score
    rw [sum_comm]
    refine (sum_le_sum step).trans ?_
    rw [← mul_sum,total]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)).trans_eq (mul_one _)
  refine ⟨D, filter_subset _ _, ?_, ?_⟩
  · have small : ∑ _ ∈ Q \ D, (4:ℝ) ≤ ∑ t ∈ Q, score t := by
      refine le_trans (sum_le_sum fun t ht => ?_) (sum_le_sum_of_subset_of_nonneg
        sdiff_subset (fun t _ _ => sum_nonneg fun i _ => hn i t))
      obtain ⟨ha,hb⟩ := mem_sdiff.mp ht
      exact le_of_not_ge (fun he => hb (mem_filter.mpr ⟨ha,he⟩))
    have hn' := small.trans bound
    rw [sum_const,nsmul_eq_mul,mul_comm] at hn'
    exact_mod_cast hn'
  intro t ht
  have h : score t ≤ 4 := (mem_filter.mp ht).2
  rintro (_|k) hk hN x hx
  · omega
  have hh := (single_le_sum (f:=fun i => H i t) (fun i _ => hn i t)
    (mem_range.mpr (show k < N by omega))).trans h
  have he := (single_le_sum (f:=fun x => f (k+1) x t) (fun x _ => nn _ _ _) hx).trans hh
  have h' := (div_le_iff₀ (by positivity)).mp he
  rw [pow_add _ _ 2,mul_comm]
  exact_mod_cast h'
end Screen
end FixedShifts
