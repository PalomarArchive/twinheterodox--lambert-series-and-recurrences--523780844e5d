module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasB.Cost.Cluster
public import LucasB.Cost.Totient

@[expose] public section

/-!
# Pointwise bounds for `b_{K,d}` on each piece ([P] Prop 6.5(ii), "`b_{K,d} ≤ K F(d/K) + 3`")

`bNew' K d` is `b_{K,d}` with the factor `d = 1` removed (it is treated separately, `bNew_one_le`).

* even `d = 2e`: `b ≤ 3K` (`bNew_even_le_three`); `b ≤ 4K − 4e + 3` for `K/4 < e ≤ K` (`bNew_even_mid`); `0` for `e > K`;
* odd `d` with `⌊K/d⌋ = q`: `b ≤ B` in chord form (`bNew_odd_seg`);
  `b ≤ W + ρ ≤ 5K − 9d/2 + 5/2` for `2K/3 < d ≤ K` (`bNew_odd_W`); `b = ρ = K − (d+1)/2` for `K < d ≤ 2K`; `0` beyond;
* tail: `d · b ≤ (K² + 10Kd + 18d² + 8d)/4` for odd `d ≤ K` (`bNew_odd_tail`);
* count: `d · b_{K,d} ≤ K² + 12Kd` for `d ≥ 2` (`bNew_count`), hence `∑_d b_{K,d} ≤ 64 K² (1 + log K)`.
-/

open Finset

namespace LucasB.Cost

open LucasInd

/-- `b_{K,d}` without the factor `d = 1`. -/
def bNew' (K d : ℕ) : ℕ := if d = 1 then 0 else bNew K d

theorem bNew_even {K e : ℕ} (he : 1 ≤ e) :
    bNew K (2 * e) = if e ≤ K then min (Wsum K e) (3 * K) else 0 := by
  unfold bNew
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 2 * e / 2 = e by omega]

theorem bNew_odd {K d : ℕ} (hd : 3 ≤ d) (hodd : d % 2 = 1) :
    bNew K d = if d ≤ K then min (Wsum K d + rhoA K d) (Bsum K d) else rhoA K d := by
  unfold bNew
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem bNew_even_le_three {K e : ℕ} (he : 1 ≤ e) : bNew K (2 * e) ≤ 3 * K := by
  rw [bNew_even he]; split_ifs
  · exact min_le_right _ _
  · exact Nat.zero_le _

theorem bNew_even_le_W {K e : ℕ} (he : 1 ≤ e) (heK : e ≤ K) : bNew K (2 * e) ≤ Wsum K e := by
  rw [bNew_even he, if_pos heK]; exact min_le_left _ _

theorem bNew_even_mid {K e : ℕ} (he : 1 ≤ e) (heK : e ≤ K) (h4 : K < 4 * e) :
    (bNew K (2 * e) : ℝ) ≤ 4 * K - 4 * e + 3 := by
  have h1 := bNew_even_le_W he heK
  have h2 := Wsum_small he heK h4
  have : ((bNew K (2 * e) + 4 * e : ℕ) : ℝ) ≤ ((4 * K + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  push_cast at this; linarith

theorem bNew_even_big {K e : ℕ} (he : K < e) : bNew K (2 * e) = 0 := by
  rw [bNew_even (by omega), if_neg (by omega)]

theorem div_eq_of_seg {K q d : ℕ} (hq : 1 ≤ q) (h1 : K / (q + 1) < d) (h2 : d ≤ K / q) :
    K / d = q ∧ 1 ≤ d ∧ d ≤ K := by
  have hd : 1 ≤ d := lt_of_le_of_lt (Nat.zero_le _) h1
  have hdK : d ≤ K := h2.trans (Nat.div_le_self K q)
  refine ⟨?_, hd, hdK⟩
  have a1 : d * q ≤ K := (Nat.le_div_iff_mul_le (by omega)).mp h2
  have a2 : K < d * (q + 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp h1
  apply le_antisymm
  · have : K / d < q + 1 := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact a2)
    omega
  · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact a1)

/-- On the segment `⌊K/d⌋ = q`, `b' ≤ B = K(c̃(q+1) − c̃(q)) + d((q+1)c̃(q) − q c̃(q+1)) + (c̃′(q) − c̃(q))`. -/
theorem bNew_odd_seg {K q d : ℕ} (hq : 1 ≤ q) (h1 : K / (q + 1) < d) (h2 : d ≤ K / q) (hodd : d % 2 = 1) :
    (bNew' K d : ℝ) ≤ K * ((cT (q + 1) : ℝ) - cT q) + d * ((q + 1) * (cT q : ℝ) - q * cT (q + 1)) +
      ((cT' q : ℝ) - cT q) := by
  obtain ⟨hdq, hd, hdK⟩ := div_eq_of_seg hq h1 h2
  have hB := Bsum_real hd hdK
  rw [hdq] at hB
  rw [← hB]
  unfold bNew'
  split_ifs with h
  · simp
  · rw [bNew_odd (by omega) hodd, if_pos hdK]
    exact_mod_cast min_le_right _ _

theorem bNew_odd_W {K d : ℕ} (hK : 1 ≤ K) (h1 : 2 * K / 3 < d) (h2 : d ≤ K) (hodd : d % 2 = 1) :
    (bNew' K d : ℝ) ≤ 5 * K - 9 / 2 * d + 5 / 2 := by
  unfold bNew'
  split_ifs with h
  · subst h; push_cast
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  · rw [bNew_odd (by omega) hodd, if_pos h2]
    have hW := Wsum_small (by omega : 1 ≤ d) h2 (by omega)
    have hr : 2 * rhoA K d + d + 1 = 2 * K := by unfold rhoA; omega
    have hm := min_le_left (Wsum K d + rhoA K d) (Bsum K d)
    generalize min (Wsum K d + rhoA K d) (Bsum K d) = mm at hm ⊢
    generalize Wsum K d = W at hm hW
    generalize rhoA K d = R at hm hr
    have c1 : ((W + 4 * d : ℕ) : ℝ) ≤ ((4 * K + 3 : ℕ) : ℝ) := by exact_mod_cast hW
    have c2 : ((2 * R + d + 1 : ℕ) : ℝ) = ((2 * K : ℕ) : ℝ) := by exact_mod_cast hr
    have c3 : ((mm : ℕ) : ℝ) ≤ ((W + R : ℕ) : ℝ) := by exact_mod_cast hm
    push_cast at c1 c2 c3
    linarith

theorem bNew_odd_rho {K d : ℕ} (hK : 1 ≤ K) (h1 : K < d) (h2 : d ≤ 2 * K) (hodd : d % 2 = 1) :
    (bNew' K d : ℝ) ≤ K - d / 2 - 1 / 2 := by
  unfold bNew'
  rw [if_neg (by omega), bNew_odd (by omega) hodd, if_neg (by omega)]
  have hr : 2 * rhoA K d + d + 1 = 2 * K := by unfold rhoA; omega
  have c2 : ((2 * rhoA K d + d + 1 : ℕ) : ℝ) = ((2 * K : ℕ) : ℝ) := by exact_mod_cast hr
  push_cast at c2
  linarith

theorem bNew_odd_zero {K d : ℕ} (h1 : 2 * K < d) (hodd : d % 2 = 1) : bNew' K d = 0 := by
  unfold bNew'
  split_ifs with h
  · rfl
  · rw [bNew_odd (by omega) hodd, if_neg (by omega)]; unfold rhoA; omega

theorem bNew_odd_tail {K d : ℕ} (h2 : d ≤ K) (hodd : d % 2 = 1) :
    (d : ℝ) * bNew' K d ≤ ((K : ℝ) ^ 2 + 10 * K * d + 18 * (d : ℝ) ^ 2 + 8 * d) / 4 := by
  unfold bNew'
  split_ifs with h
  · simp; positivity
  · rw [bNew_odd (by omega) hodd, if_pos h2]
    have hB := four_mul_Bsum_le (by omega : 1 ≤ d) h2
    have hm := min_le_right (Wsum K d + rhoA K d) (Bsum K d)
    have h3 : 4 * d * min (Wsum K d + rhoA K d) (Bsum K d) ≤ K ^ 2 + 10 * K * d + 18 * d ^ 2 + 8 * d :=
      le_trans (Nat.mul_le_mul_left _ hm) hB
    generalize min (Wsum K d + rhoA K d) (Bsum K d) = mm at h3 ⊢
    have c : ((4 * d * mm : ℕ) : ℝ) ≤ ((K ^ 2 + 10 * K * d + 18 * d ^ 2 + 8 * d : ℕ) : ℝ) := by
      exact_mod_cast h3
    push_cast at c
    linarith

/-! ### The number of factors -/

theorem bNew_count {K d : ℕ} (hd : 2 ≤ d) : d * bNew K d ≤ K ^ 2 + 12 * K * d := by
  rcases Nat.even_or_odd d with ⟨e, he⟩ | hodd
  · have he' : d = 2 * e := by omega
    subst he'
    by_cases heK : e ≤ K
    · have h1 := bNew_even_le_W (by omega : 1 ≤ e) heK
      have h2 := Wsum_le_Bsum K e
      have h3 := four_mul_Bsum_le (by omega : 1 ≤ e) heK
      have h4 : 2 * e * bNew K (2 * e) ≤ 2 * e * Bsum K e := Nat.mul_le_mul_left _ (h1.trans h2)
      nlinarith
    · rw [bNew_even_big (by omega)]; simp
  · have hodd' : d % 2 = 1 := Nat.odd_iff.mp hodd
    rw [bNew_odd (by omega) hodd']
    split_ifs with hdK
    · have h3 := four_mul_Bsum_le (by omega : 1 ≤ d) hdK
      have h4 : d * min (Wsum K d + rhoA K d) (Bsum K d) ≤ d * Bsum K d :=
        Nat.mul_le_mul_left _ (min_le_right _ _)
      nlinarith
    · have : rhoA K d ≤ K := by unfold rhoA; omega
      have h4 : d * rhoA K d ≤ d * K := Nat.mul_le_mul_left _ this
      nlinarith

theorem bNew_one_le (K : ℕ) (hK : 1 ≤ K) : bNew K 1 ≤ 13 * K ^ 2 := by
  unfold bNew
  rw [if_neg (by omega), if_pos rfl]
  have h1 := LucasInd.Cost.cW_bound K hK
  have h2 := LucasInd.Cost.cW'_le K
  have h3 : (K - 5) ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left (Nat.sub_le K 5) 2
  have h4 : K ≤ K ^ 2 := Nat.le_self_pow (by norm_num) K
  omega

theorem sum_bNew_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ d ∈ Icc 1 (4 * K), (bNew K d : ℝ) ≤ 64 * (K : ℝ) ^ 2 * (1 + Real.log K) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hlog := Real.log_natCast_nonneg K
  have hpt : ∀ d ∈ Icc 1 (4 * K), (bNew K d : ℝ) ≤
      (if d = 1 then (13 * K ^ 2 : ℝ) else 0) + ((K : ℝ) ^ 2 * (1 / d) + 12 * K) := by
    intro d hd
    have hd1 := (mem_Icc.mp hd).1
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd1
    split_ifs with h
    · subst h
      have := bNew_one_le K hK
      have c : ((bNew K 1 : ℕ) : ℝ) ≤ ((13 * K ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at c
      have : (0 : ℝ) ≤ (K : ℝ) ^ 2 * (1 / 1) + 12 * K := by positivity
      linarith
    · have hc := bNew_count (K := K) (by omega : 2 ≤ d)
      have c : ((d * bNew K d : ℕ) : ℝ) ≤ ((K ^ 2 + 12 * K * d : ℕ) : ℝ) := by exact_mod_cast hc
      push_cast at c
      rw [zero_add]
      have e : (K : ℝ) ^ 2 * (1 / d) + 12 * K = ((K : ℝ) ^ 2 + 12 * K * d) / d := by field_simp
      rw [e, le_div_iff₀ hdr]
      nlinarith [c]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Icc 1 (4 * K)) 1, if_pos (mem_Icc.mpr ⟨le_rfl, by omega⟩),
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul]
  have hh : ∑ d ∈ Icc 1 (4 * K), (1 : ℝ) / d ≤ 1 + Real.log ((4 * K : ℕ) : ℝ) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Finset.Icc_add_one_left_eq_Ioc]; exact sum_inv_le_log _
  have hl4 : Real.log ((4 * K : ℕ) : ℝ) ≤ 2 + Real.log K := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity)]
    have : Real.log 4 < 2 := by
      have := Real.log_two_lt_d9
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    linarith
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  have h5 : (K : ℝ) ^ 2 * ∑ d ∈ Icc 1 (4 * K), (1 : ℝ) / d ≤ (K : ℝ) ^ 2 * (3 + Real.log K) :=
    mul_le_mul_of_nonneg_left (by linarith) hK2
  push_cast
  nlinarith [mul_nonneg hK2 hlog]

end LucasB.Cost
