module

public import QChi3.Cost.Weights

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

-- Pattern of telaviv/lucas-b-irrationality, LucasB/Cost/Numeric.lean (exact segment integrals in `ℚ`).

/-!
# The segment integrals ([P] §6.1 "Evaluation", done exactly in `ℚ`)

On the segment `x = d/M ∈ (1/(q+1), 1/q]` the case-A weight is `Ē/M ≤ α_q + β_q x` (the chord of `c_A(m)/m`),
`α_q = c_A(q+1) − c_A(q)`, `β_q = (q+1)c_A(q) − q c_A(q+1)`; its main term is
`2∫ (α_q + β_q x) x dx = α_q (1/q² − 1/(q+1)²) + (2/3) β_q (1/q³ − 1/(q+1)³)` (`mAQ q`); the same with `c_B` (`mBQ q`).
`sum_mAQ_le`: `∑_{2 ≤ q < 20} mAQ q ≤ 0.5504` (exact value `0.55032377…`);
`sum_mBQ_le`: `∑_{2 ≤ q < 20} mBQ q ≤ 0.1134` (exact value `0.11331397…`).
-/

open Finset

namespace QChi3.Cost

/-- The main term of the case-A segment `q`. -/
def mAQ (q : ℕ) : ℚ :=
  ((cA (q + 1) : ℚ) - cA q) * (1 / (q : ℚ) ^ 2 - 1 / ((q : ℚ) + 1) ^ 2) +
    2 / 3 * (((q : ℚ) + 1) * cA q - q * cA (q + 1)) * (1 / (q : ℚ) ^ 3 - 1 / ((q : ℚ) + 1) ^ 3)

/-- The main term of the case-B segment `q`. -/
def mBQ (q : ℕ) : ℚ :=
  ((cB (q + 1) : ℚ) - cB q) * (1 / (q : ℚ) ^ 2 - 1 / ((q : ℚ) + 1) ^ 2) +
    2 / 3 * (((q : ℚ) + 1) * cB q - q * cB (q + 1)) * (1 / (q : ℚ) ^ 3 - 1 / ((q : ℚ) + 1) ^ 3)

theorem sum_mAQ_le : ∑ q ∈ Ico 2 20, mAQ q ≤ 5504 / 10000 := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [mAQ, cA]

theorem sum_mBQ_le : ∑ q ∈ Ico 2 20, mBQ q ≤ 1134 / 10000 := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [mBQ, cB]

theorem sum_mBQ_nonneg : 0 ≤ ∑ q ∈ Ico 2 20, mBQ q := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [mBQ, cB]

theorem sum_mAQ_nonneg : 0 ≤ ∑ q ∈ Ico 2 20, mAQ q := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [mAQ, cA]

end QChi3.Cost
