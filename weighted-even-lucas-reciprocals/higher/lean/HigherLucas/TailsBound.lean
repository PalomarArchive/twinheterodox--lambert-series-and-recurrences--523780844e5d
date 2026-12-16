module

public import HigherLucas.EntryBound

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Real

variable {b : ℝ} {k m r i s j : ℕ}

lemma correction_bound (h : ∀ j, |1/(1-b^pole j)| ≤ 2) (s i : ℕ) :
    |correction b s i| ≤ 4*((i:ℝ)+1)*2^(s+1) := by
  have hp (j : ℕ) : |kernel s (b^pole j)| ≤ 2^(s+1) := by
    simpa only [kernel,←abs_pow,div_pow,one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (h j) (s+1)
  have ht (x y : ℝ) : |2*x| ≤ y ↔ 2*|x| ≤ y := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hu (j : ℕ) := (ht _ _).mpr (mul_le_mul_of_nonneg_left (hp j) (by norm_num : (0:ℝ)≤2))
  induction i with
  | zero =>
    have H := hu 0
    rw [pole_zero,zpow_one] at H
    rw [correction]
    exact (abs_sub _ _).trans (by
      rw [abs_one,Nat.cast_zero]
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=s+1)])
  | succ i ih =>
    rw [correction,Nat.cast_succ]
    exact (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans (by
      rw [abs_neg]; linarith [hu i,hu (i+1)]))

lemma tail_bounds (h : Base b) (hi : i < k) (hs : s ≤ 2*m) :
    |correction b s i| ≤ 4*exp k*2^(2*m+1) ∧
    |correction b⁻¹ s i| ≤ 4*exp k*2^(2*m+1) := by
  have he : (i:ℝ)+1 ≤ exp k := by
    exact (add_le_add_left (by exact_mod_cast hi.le : (i:ℝ) ≤ k) 1).trans (add_one_le_exp _)
  have hb (v : ℝ) (hv : ∀ j, |1/(1-v^pole j)| ≤ 2) :
      |correction v s i| ≤ 4*exp k*2^(2*m+1) := by
    apply (correction_bound hv _ _).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num))
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
  constructor
  · exact hb _ (fun j ↦ unit_gap h (by unfold pole;omega))
  · exact hb _ (fun j ↦ by rw [inv_zpow,←zpow_neg]; exact unit_gap h (by unfold pole;omega))

def tailConstant (m : ℕ) :=
  4*(2:ℝ)^(2*m+1) + ∑ s ∈ range (2*m+1), ∑ j ∈ range (m+1),
    2*|(numerator s j:ℝ) / s.factorial|

lemma tailConstant_pos (m : ℕ) : 0 < tailConstant m := by
  unfold tailConstant
  positivity

lemma tail_constant (hs : s ≤ 2*m) (hj : j ≤ m) :
    4*(2:ℝ)^(2*m+1) ≤ tailConstant m ∧
      2*|(numerator s (j-1):ℝ) / s.factorial| ≤ tailConstant m := by
  unfold tailConstant
  refine ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_of_le (by positivity) ?_⟩
  refine le_trans ?_ (single_le_sum (f:=fun t ↦ ∑ j ∈ range (m+1),
    2*|(numerator t j:ℝ) / t.factorial|) (fun _ _ ↦ by positivity) (mem_range.mpr (show s < 2*m+1 by omega)))
  exact single_le_sum (f:=fun i ↦ 2*|(numerator s i:ℝ) / s.factorial|)
    (fun _ _ ↦ by positivity) (mem_range.mpr (by omega))

end HigherLucas
