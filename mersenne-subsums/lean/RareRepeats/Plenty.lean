module

public import RareRepeats.PrimeGap

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Mesh
open Real Filter Topology

theorem growth (K : ℝ) (d : ℕ) :
    ∀ᶠ r : ℕ in atTop, K * (r:ℝ)^d < 2^r := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one d
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr
  simp only [one_div,inv_pow,← div_eq_mul_inv,← mul_div_assoc] at hr
  simpa using (div_lt_iff₀ (by positivity : (0:ℝ) < 2^r)).mp hr

theorem plenty (h : PrimeEstimate) : ∀ᶠ r : ℕ in atTop, Plenty r := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h (1/1000000) (by norm_num))
  filter_upwards [eventually_ge_atTop 1, growth 1000000 3,
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually
      (eventually_ge_atTop M)] with r hr h3 hm
  have cost (x : ℝ) (hl : 2^r ≤ x) (hu : x ≤ 4*2^r) :
      |theta x - x| * (r:ℝ)^2 ≤ 2^r/50000 := by
    have h1 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ r/2) (log_range hr hl hu).1 2
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (theta x-x))
    linarith only [h2,hM x (hm.trans hl),hu,show (0:ℝ) < 2^r by positivity]
  intro x y hx hy hg
  have hxy : x ≤ y := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 10000*(r:ℝ)^2) (sub_nonpos.mpr hn.le)
    linarith only [this,hg,show (0:ℝ) < 2^r by positivity]
  apply many ((by positivity : (0:ℝ) < 2^r).trans_le hx) hxy (log_range hr (hx.trans hxy) hy).2
  have hl := mul_le_mul_of_nonneg_right (le_abs_self (theta x-x)) (sq_nonneg (r:ℝ))
  have hu := mul_le_mul_of_nonneg_right (neg_le_abs (theta y-y)) (sq_nonneg (r:ℝ))
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (r:ℝ))
  linarith only [hl.trans (cost x hx (hxy.trans hy)),hu.trans (cost y (hx.trans hxy) hy),h3,hg,show (0:ℝ) < 2^r by positivity]

end Mesh
end RareRepeats
