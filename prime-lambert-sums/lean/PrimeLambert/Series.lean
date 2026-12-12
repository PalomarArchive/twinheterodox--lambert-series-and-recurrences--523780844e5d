module

public import PrimeLambert.Definitions

@[expose] public section
noncomputable section
namespace PrimeLambert
open Finset


theorem kernel_bound (p : ℕ) : 0 ≤ kernel p ∧ kernel p ≤ 2 * (1/2:ℝ)^p := by
  unfold kernel
  split
  next hp =>
    have h : (2:ℝ)^1 ≤ 2^p := pow_le_pow_right₀ (by norm_num) hp.one_lt.le
    rw [pow_one] at h
    have : (0:ℝ) < 2^p-1 := by linarith
    rw [one_div_pow, ← mul_div_assoc, mul_one]
    exact ⟨by positivity, (div_le_div_iff₀ this (by positivity)).2 (by linarith)⟩
  next => exact ⟨le_rfl, by positivity⟩

theorem kernel_summable : Summable kernel :=
  .of_nonneg_of_le (fun p => (kernel_bound p).1) (fun p => (kernel_bound p).2)
    (summable_geometric_two.mul_left 2)

theorem convergence (w : ℕ → ℝ) (J : ℝ) (h : ∀ p, |w p| ≤ J) :
    Summable (fun p => w p * kernel p) := by
  apply Summable.of_norm_bounded (g := fun p => J * kernel p) (kernel_summable.mul_left J)
  intro p
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_bound p).1]
  exact mul_le_mul_of_nonneg_right (h p) (kernel_bound p).1

theorem class_convergence (d a : ℕ) :
    Summable (fun p => (if p % d = a then 1 else 0 : ℝ) * kernel p) :=
  convergence _ 1 (by intro p; split <;> norm_num)

theorem reduced_iff (p d : ℕ) (hd : 0 < d) :
    p % d ∈ reduced d ↔ p.Coprime d := by
  simp only [reduced, mem_filter, mem_range, Nat.mod_lt p hd, true_and, Nat.Coprime]
  rw [Nat.gcd_comm p d, ← Nat.gcd_rec d p]

end PrimeLambert
