module

public import SparseLambert.Rational
public import PrimePowersLambert.Definitions

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def mean (n : ℕ) (f : ℕ → ℝ) : ℝ := (∑ i ∈ range n, f i) / n

def moment (n : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ := mean n (fun i => (f i)^k)

theorem mean_add (n : ℕ) (f g : ℕ → ℝ) :
    mean n (fun i => f i + g i) = mean n f + mean n g := by
  rw [mean,mean,mean,sum_add_distrib,add_div]

theorem mean_sub (n : ℕ) (f g : ℕ → ℝ) :
    mean n (fun i => f i - g i) = mean n f - mean n g := by
  rw [mean,mean,mean,sum_sub_distrib,sub_div]

theorem mean_mul (n : ℕ) (r : ℝ) (f : ℕ → ℝ) :
    mean n (fun i => r * f i) = r * mean n f := by
  rw [mean,mean,← mul_sum,mul_div_assoc]

theorem mean_mul' (n : ℕ) (f : ℕ → ℝ) (r : ℝ) :
    mean n (fun i => f i * r) = mean n f * r := by
  rw [mean,mean,← sum_mul,div_mul_eq_mul_div]

theorem mean_const {n : ℕ} (hn : 0 < n) (r : ℝ) : mean n (fun _ => r) = r := by
  rw [mean,sum_const,nsmul_eq_mul,card_range]
  field_simp

theorem mean_sum (n : ℕ) (P : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    mean n (fun i => ∑ p ∈ P, f p i) = ∑ p ∈ P, mean n (f p) := by
  simp only [mean,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem mean_le (n : ℕ) {f g : ℕ → ℝ} (h : ∀ i < n, f i ≤ g i) :
    mean n f ≤ mean n g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum (fun i hi => h i (mem_range.mp hi))

theorem mean_abs (n : ℕ) (f : ℕ → ℝ) : |mean n f| ≤ mean n (fun i => |f i|) := by
  rw [mean,mean,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)

theorem integer_test (x : ℝ) (z : ℤ) : x^2-x^4 ≤ 2*|x-z| := by
  let y := |x|
  have hy : 0 ≤ y := abs_nonneg _
  have he : x^2 - x^4 = y*(1-y)*(y*(1+y)) := by
    calc
      _ = y^2-y^4 := by unfold y; rw [sq_abs,show |x|^4=(|x|^2)^2 by ring,sq_abs];ring
      _ = _ := by ring
  rcases le_total y 1 with h|h
  · rw [he]
    have h₁ : y*(1-y) ≤ |x-z| := by
      by_cases hz : z = 0
      · rw [hz,Int.cast_zero,sub_zero]
        change y*(1-y) ≤ y
        nlinarith
      have hz' : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
      have ht := abs_sub_le (z:ℝ) x 0
      rw [sub_zero,sub_zero,abs_sub_comm] at ht
      have hu : 1-y ≤ |x-z| := by unfold y;linarith
      nlinarith
    rw [mul_comm 2]
    exact mul_le_mul h₁ (by nlinarith) (by positivity) (abs_nonneg _)
  rw [he]
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hy (by linarith)) (by positivity)) (by positivity)

end PrimePowersLambert
