module

public import SignedSquares.Lambert

@[expose] public section
noncomputable section
namespace SignedSquares
open Real IntermediateField QChi3.Denom
open scoped goldenRatio

def fibSeries : ℝ :=
  ∑' k : ℕ, ((1:ℝ)/(Nat.fib (6*k+2):ℝ)^2 - 1/(Nat.fib (6*k+4):ℝ)^2)

def fibStride (a : ℕ) :=
  ∑' n : ℕ, (QChi3.chi n:ℝ)/(Nat.fib (2*a*n):ℝ)^2

theorem reciprocal (x y : ℝ) (hx : x ≠ 0) :
    1 / ((x-x⁻¹)/y)^2 = y^2 * g2 (x^2) := by
  rw [g2,div_pow,one_div,inv_div,show x-x⁻¹ = -(1-x^2)/x by field_simp;ring,
    div_pow,neg_sq,div_div_eq_mul_div,mul_div_assoc]

theorem fib_term (a n : ℕ) :
    (1:ℝ)/(Nat.fib (2*a*n):ℝ)^2 = 5 * g2 ((φ^(2*(2*a)))^n) := by
  rw [show 2*a*n = 2*(a*n) by ring,coe_fib_eq,WeightedLucas.even_conj,
    reciprocal _ _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one one_lt_goldenRatio))),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),← pow_mul,← pow_mul]
  congr 3
  ring

theorem scaled_exclusion {b c : ℝ} (hb : 1 < b) {m : ℕ} (hm : (m:ℝ) = b+b⁻¹)
    (h : ℚ⟮c⟯ ≤ ℚ⟮b⟯) (d : ℝ) (hd : d ∈ ℚ⟮c⟯) (hn : d ≠ 0) : d * xi b ∉ ℚ⟮c⟯ := by
  obtain ⟨hi,hc⟩ := WeightedLucas.quadratic hb hm
  intro he
  apply exclusion b hi hb hc
  have ht := div_mem he hd
  rw [mul_div_cancel_left₀ _ hn] at ht
  exact h ht

theorem phi_exclusion (a : ℕ) (ha : 1 ≤ a) : 5 * xi (φ^(2*a)) ∉ ℚ⟮√5⟯ := by
  have h := WeightedLucas.binet (2*a)
  rw [WeightedLucas.even_conj] at h
  apply scaled_exclusion (one_lt_pow₀ one_lt_goldenRatio (by omega : 2*a ≠ 0)) h
    (WeightedLucas.generated a ha) _ _ (by norm_num)
  exact_mod_cast IntermediateField.natCast_mem ℚ⟮√5⟯ 5

theorem fib_identity : fibSeries = 5 * xi (φ^4) := by
  have hs := paired (one_lt_pow₀ one_lt_goldenRatio (by decide : (4:ℕ) ≠ 0))
  rw [fibSeries,← hs.tsum_eq,← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [mul_sub,show 6*k+2=2*1*(3*k+1) by ring,show 6*k+4=2*1*(3*k+2) by ring,
    fib_term,fib_term]

theorem fibonacci : fibSeries ∉ ℚ⟮√5⟯ := by
  rw [fib_identity]
  exact phi_exclusion 2 (by decide)

theorem irrational : Irrational fibSeries := by
  rintro ⟨r,hr⟩
  apply fibonacci
  rw [← hr]
  exact ℚ⟮√5⟯.algebraMap_mem r

theorem strides (a : ℕ) (ha : 1 ≤ a) : fibStride a ∉ ℚ⟮√5⟯ := by
  have hs := signed (one_lt_pow₀ one_lt_goldenRatio (by omega : 2*(2*a) ≠ 0))
  have he : fibStride a = 5 * xi (φ^(2*(2*a))) := by
    rw [fibStride,← hs.tsum_eq,← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [mul_left_comm,← fib_term,← mul_div_assoc,mul_one]
  rw [he]
  exact phi_exclusion _ (by omega)

end SignedSquares
