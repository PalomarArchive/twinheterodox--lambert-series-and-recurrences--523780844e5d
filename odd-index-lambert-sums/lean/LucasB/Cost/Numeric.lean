module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasB.Cost.Cluster

@[expose] public section

/-!
# The segment integrals ([P] Prop 6.5(i), done exactly in `ℚ`)

On the segment `x ∈ (1/(q+1), 1/q]` the odd weight is `B/K = α_q + β_q x + γ_q/K` (the chord of `c̃(m)/m`), with
`α_q = c̃(q+1) − c̃(q)`, `β_q = (q+1)c̃(q) − q c̃(q+1)`.  Its main term is `2∫ (α_q + β_q x) x dx =
α_q (1/q² − 1/(q+1)²) + (2/3) β_q (1/q³ − 1/(q+1)³)` (`mqQ q`).  `sum_mqQ_le`: the sum over `2 ≤ q < 30`
is `≤ 0.771952` (exact value `0.7719516…`, script `scripts/num.py`).
-/

open Finset

namespace LucasB.Cost

open LucasInd

/-- `c̃(m)` in closed form (computable). -/
def ctv (m : ℕ) : ℕ :=
  if m = 0 then 1 else if m = 1 then 1 else if m = 2 then 5 else if m = 3 then 9
  else (m + 3) ^ 2 / 4 + (m - 2) / 2

theorem cT_eq_ctv (m : ℕ) : cT m = ctv m := by
  unfold ctv
  split_ifs with h0 h1 h2 h3
  · subst h0; decide
  · subst h1; decide
  · subst h2; decide
  · subst h3; decide
  · exact cT_closed (by omega)

/-- The main term of the segment `q`. -/
def mqQ (q : ℕ) : ℚ :=
  ((ctv (q + 1) : ℚ) - ctv q) * (1 / (q : ℚ) ^ 2 - 1 / ((q : ℚ) + 1) ^ 2) +
    2 / 3 * (((q : ℚ) + 1) * ctv q - q * ctv (q + 1)) * (1 / (q : ℚ) ^ 3 - 1 / ((q : ℚ) + 1) ^ 3)

theorem sum_mqQ_le : ∑ q ∈ Ico 2 30, mqQ q ≤ 48247 / 62500 := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [mqQ, ctv]

end LucasB.Cost
