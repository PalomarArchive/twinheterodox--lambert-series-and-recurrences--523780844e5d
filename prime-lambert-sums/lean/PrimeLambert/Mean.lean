module

public import PrimeLambert.Series

@[expose] public section
noncomputable section
namespace PrimeLambert
open Finset


theorem av_const {s : Finset ℕ} (hs : s.Nonempty) (c : ℝ) :
    avg s (fun _ => c) = c := by
  have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  rw [avg, sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ h]

theorem av_le {s : Finset ℕ} {f g : ℕ → ℝ} (h : ∀ i ∈ s, f i ≤ g i) :
    avg s f ≤ avg s g :=
  mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)

theorem av_abs (s : Finset ℕ) (f : ℕ → ℝ) : |avg s f| ≤ avg s (fun i => |f i|) := by
  rw [avg, avg, abs_mul, abs_of_nonneg (show 0 ≤ (s.card : ℝ)⁻¹ by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)

theorem av_mul (s : Finset ℕ) (a : ℝ) (f : ℕ → ℝ) :
    avg s (fun i => a * f i) = a * avg s f := by
  rw [avg, avg, ← mul_sum, mul_left_comm]

theorem av_sub (s : Finset ℕ) (f g : ℕ → ℝ) :
    avg s (fun i => f i - g i) = avg s f - avg s g := by
  rw [avg, avg, avg, sum_sub_distrib, mul_sub]

theorem av_sum (s r : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    avg s (fun i => ∑ j ∈ r, f j i) = ∑ j ∈ r, avg s (f j) := by
  simp only [avg]; rw [sum_comm, mul_sum]

theorem av_congr {s : Finset ℕ} {f g : ℕ → ℝ} (h : ∀ i ∈ s, f i = g i) :
    avg s f = avg s g := by rw [avg, avg, sum_congr rfl h]

end PrimeLambert
