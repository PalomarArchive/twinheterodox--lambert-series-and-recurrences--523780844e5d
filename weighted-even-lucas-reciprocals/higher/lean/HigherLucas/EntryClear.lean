module

public import HigherLucas.BaseClear

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Polynomial


variable {b : ℝ} {i k : ℕ}

lemma expansion_eq (b : ℝ) (k A r i : ℕ) :
    expansion ((range (2*k)).erase i) (node b k) A (node b k i) (topPoly b k A r) =
      C ((divisor b k i)⁻¹ ^ A) * analyticPart b k A r i := by
  rw [expansion,analyticPart,divisor,← prod_inv_distrib,map_pow,map_prod,← Finset.prod_pow]
  simp only [seriesAt,mul_pow,prod_mul_distrib,localRatio]
  ring

lemma entry_eq (b : ℝ) (k A r i s : ℕ) :
    entry b k A r i s = (divisor b k i)⁻¹ ^ A * (analyticPart b k A r i).coeff (A-1-s) := by
  rw [entry,residue,expansion_eq,coeff_C_mul]

lemma entry_cleared (h : Base b) (hi : i < 2*k) (A r s : ℕ) :
    IntegralPair b (whole b (2*k)^A * upper b k^(A-1-s) * entry b k A r i s)
      (whole b⁻¹ (2*k)^A * upper b⁻¹ k^(A-1-s) * entry b⁻¹ k A r i s) := by
  have p := h.mul (h.pow (base_clear h hi) A) (analyticPart_int h hi A r (A-1-s))
  rw [entry_eq,entry_eq]
  simp only [mul_pow] at p
  convert p using 1 <;> ring

def both (b : ℝ) (k A : ℕ) := (whole b (2*k) * upper b k)^A

lemma weight_cleared (h : Base b) (hi : i < k) (m r s : ℕ) (hs : s ≤ 2*m) :
    IntegralPair b (both b k (2*m+1) * weight b m k r i s)
      (both b⁻¹ k (2*m+1) * other b m k r i s) := by
  rw [←weight_flip b m r s hi,weight,weight,both,both,mul_pow,mul_pow,
    show upper b k ^ (2*m+1) = upper b k ^ (2*m+1-1-s) * upper b k^(s+1) by
      rw [←pow_add,show 2*m+1-1-s+(s+1)=2*m+1 by omega],
    show upper b⁻¹ k ^ (2*m+1) = upper b⁻¹ k ^ (2*m+1-1-s) * upper b⁻¹ k^(s+1) by
      rw [←pow_add,show 2*m+1-1-s+(s+1)=2*m+1 by omega]]
  convert h.mul (entry_cleared h (show k+i < 2*k by omega) (2*m+1) r s)
    (h.pow (h.upper k) (s+1)) using 1 <;> ring

lemma constant_cleared (h : Base b) (hi : i < k) (m r s : ℕ) (hs : s ≤ 2*m) :
    IntegralPair b (both b k (2*m+1) * (weight b m k r i s * correction b s i))
      (both b⁻¹ k (2*m+1) * (other b m k r i s * correction b⁻¹ s i)) := by
  rw [←weight_flip b m r s hi,weight,weight,both,both,mul_pow,mul_pow,
    show upper b k ^ (2*m+1) = upper b k ^ (2*m+1-1-s) * upper b k^(s+1) by
      rw [←pow_add,show 2*m+1-1-s+(s+1)=2*m+1 by omega],
    show upper b⁻¹ k ^ (2*m+1) = upper b⁻¹ k ^ (2*m+1-1-s) * upper b⁻¹ k^(s+1) by
      rw [←pow_add,show 2*m+1-1-s+(s+1)=2*m+1 by omega]]
  convert h.mul (entry_cleared h (show k+i < 2*k by omega) (2*m+1) r s)
    (clear_correction h s i hi) using 1 <;> ring

end HigherLucas
