module

public import HigherLucas.Symmetry

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Polynomial


variable {b : ℝ} {k A r : ℕ}

lemma entry_total (hb : 1 < b) (hk : 2 ≤ k) (hr : 2*r < A) :
    ∑ i ∈ range (2*k), ∑ s ∈ range A, entry b k A r i s = 0 := by
  have H := resolve (by omega : 0 < A) (fun i _ ↦ node_nonzero hb k i)
    (distinct hb k).injOn _ (top_degree hb hk hr) (z:=0) (by simp)
  rw [top_eval,zero_pow (degreeShift_exact hk hr).1.ne'] at H
  simpa [kernel,entry] using H.symm

def sample (b : ℝ) (k A r j : ℕ) :=
  (-1:ℝ)^(j+1) * ratio b k A r (b^(-((2:ℤ)*(j+1))))

lemma sample_eq (hb : 1 < b) (hk : 2 ≤ k) (hr : 2*r < A) (j : ℕ) :
    2*sample b k A r j =
      ∑ i ∈ range (2*k), ∑ s ∈ range A, entry b k A r i s * shiftedTerm b s (axis k i) j := by
  have hb' := (zero_lt_one.trans hb).ne'
  have he : ratio b k A r (b^(2*((j:ℤ)+1))) = -ratio b k A r (b^(-(2*((j:ℤ)+1)))) := by
    rw [zpow_neg,ratio_inv hb' (zpow_ne_zero _ hb') hk hr,neg_neg]
  have hu : 2*sample b k A r j = (-1:ℝ)^j *
      (ratio b k A r (b^(2*((j:ℤ)+1))) - ratio b k A r (b^(-(2*((j:ℤ)+1)))) + 0) := by
    rw [he,sample]
    ring
  rw [hu,← mul_neg,resolve_grid hb hk hr,resolve_grid hb hk hr,
    ← entry_total hb hk hr]
  simp only [mul_neg,←sub_eq_add_neg,← sum_sub_distrib,←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun s _ ↦ ?_
  rw [shiftedTerm]
  ring

lemma sample_vanish (hk : 2 ≤ k) (hr : 2*r < A) (j : ℕ) (hj : j < 2*k*r) :
    sample b k A r j = 0 := by
  by_cases hb : b = 0
  · rw [sample,ratio,top_eval,hb,zero_zpow _ (by omega), zero_pow (degreeShift_exact hk hr).1.ne',
      zero_mul,zero_mul,zero_div,mul_zero]
  have hp : quad (b^(2*(j+1))) (b^(-(2*((j:ℤ)+1)))) = 0 := by
    rw [quad,zpow_neg,show (2:ℤ)*((j:ℤ)+1) = ((↑(2*(j+1):ℕ)):ℤ) by omega,zpow_natCast,
      mul_inv_cancel₀ (pow_ne_zero _ hb),sub_self,mul_zero]
  rw [sample,ratio,top_eval,prod_eq_zero (mem_range.mpr hj) hp,mul_zero,zero_div,mul_zero]

end HigherLucas
