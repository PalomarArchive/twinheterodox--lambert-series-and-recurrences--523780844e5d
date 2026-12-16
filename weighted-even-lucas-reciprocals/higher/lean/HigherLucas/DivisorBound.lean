module

public import HigherLucas.TopBound

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Real

variable {b : ℝ} {k i : ℕ}

lemma poch_small (h : Base b) (n : ℕ) : 1/4 ≤ poch (b⁻¹^2) n := by
  have hs := (block h (n:=n) (fun i ↦ -(↑(2*(i+1):ℕ):ℤ))
    (by intro i hi; omega)).1
  simpa only [poch,zpow_neg,zpow_natCast,←inv_pow,pow_mul] using hs

lemma poch_large (h : Base b) (n : ℕ) :
    exp (n*((n:ℝ)+1)*log b) / 4 ≤ |poch (b^2) n| := by
  have hb := h.pos
  have he : exp (n*((n:ℝ)+1)*log b) = b^(2*(∑ j ∈ range n, (j+1))) := by
    have ht : (n:ℝ)*(n+1) = (↑(2*(∑ j ∈ range n, (j+1)):ℕ):ℝ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ]
        push_cast at ih ⊢
        linarith
    rw [ht,exp_nat_mul,exp_log hb]
  have hl := (poch_small h n).trans (le_abs_self _)
  rw [poch_reverse hb.ne',abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,inv_pow,
    abs_of_pos (by positivity),←div_eq_inv_mul,le_div_iff₀ (by positivity)] at hl
  rw [he]
  linarith

lemma divisor_bound (h : Base b) (hi : i < 2*k) :
    |(divisor b k i)⁻¹| ≤ exp (log 16 - hurdle k i*log b) := by
  have hl := mul_le_mul ((poch_small h i).trans (le_abs_self _)) (poch_large h (2*k-1-i))
    (by positivity) (abs_nonneg _)
  rw [←abs_mul,←divisor_split h.pos.ne' hi] at hl
  have hx : exp (hurdle k i * log b) / 16 ≤ |divisor b k i| := by
    unfold hurdle
    linarith
  rw [abs_inv,←neg_sub,exp_neg]
  apply inv_anti₀ (exp_pos _)
  rw [exp_sub,exp_log (by norm_num : (0:ℝ)<16)]
  exact hx

end HigherLucas
