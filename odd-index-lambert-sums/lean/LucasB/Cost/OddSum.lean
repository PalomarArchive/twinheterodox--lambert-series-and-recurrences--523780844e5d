module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasB.Cost.Odd

@[expose] public section

/-!
# Assembly of the odd part (the pieces of `LucasB/Cost/Odd.lean`)

`odd_part`: `∑_{d ≤ 4K} φ(d)[d odd] b′_{K,d} ≤ κ_o K³ (2/3 + 47/108 + ∑_{2 ≤ q < 30} mqR q + 2/3)
+ (101/18000) K³ + C_o K² (1 + log K)`.
-/

open Finset

namespace LucasB.Cost

open LucasInd

theorem piece_B1 {K : ℕ} (hK : 1 ≤ K) :
    ∑ d ∈ Ioc (K / 2) (2 * K / 3), aOdd d * bNew' K d ≤
      ko * (K : ℝ) ^ 3 * (47 / 108) + pieceM ko 5 4 (-3) 2 * (K : ℝ) ^ 2 * (1 + Real.log K) := by
  have h1 : ∑ d ∈ Ioc (K / 2) (2 * K / 3), aOdd d * bNew' K d ≤
      ∑ d ∈ Ioc (K / 2) (2 * K / 3), aOdd d * (4 * K + (-3) * d + 2) := by
    refine sum_mul_le_of (fun n _ => aOdd_nonneg n) fun d hd ha => ?_
    have hd' := mem_Ioc.mp hd
    have := bNew_odd_seg (q := 1) le_rfl (by simpa using hd'.1) (by simp; omega) (aOdd_ne ha)
    rw [cT_one, cT_two, cT'_one] at this
    push_cast at this
    linarith
  refine h1.trans ?_
  obtain ⟨u1, u2⟩ := frac_bounds K 2 (by norm_num)
  obtain ⟨v1, v2⟩ := frac_bounds (2 * K) 3 (by norm_num)
  push_cast at u1 u2 v1 v2
  have h := piece_le asym_odd (by positivity) (by norm_num) hK 4 (-3) 2 (x := 1 / 2) (y := 2 / 3)
    (u := K / 2) (v := 2 * K / 3) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show (4 : ℝ) * ((2 / 3) ^ 2 - (1 / 2) ^ 2) + 2 / 3 * -3 * ((2 / 3) ^ 3 - (1 / 2) ^ 3) = 47 / 108 by norm_num] at h
  unfold ko
  linarith

theorem piece_W {K : ℕ} (hK : 1 ≤ K) :
    ∑ d ∈ Ioc (2 * K / 3) K, aOdd d * bNew' K d ≤
      ko * (K : ℝ) ^ 3 * (2 / 3) + pieceM ko 5 5 (-9 / 2) (5 / 2) * (K : ℝ) ^ 2 * (1 + Real.log K) := by
  have h1 : ∑ d ∈ Ioc (2 * K / 3) K, aOdd d * bNew' K d ≤
      ∑ d ∈ Ioc (2 * K / 3) K, aOdd d * (5 * K + (-9 / 2) * d + 5 / 2) := by
    refine sum_mul_le_of (fun n _ => aOdd_nonneg n) fun d hd ha => ?_
    have hd' := mem_Ioc.mp hd
    have := bNew_odd_W hK hd'.1 hd'.2 (aOdd_ne ha)
    linarith
  refine h1.trans ?_
  obtain ⟨u1, u2⟩ := frac_bounds (2 * K) 3 (by norm_num)
  push_cast at u1 u2
  have h := piece_le asym_odd (by positivity) (by norm_num) hK 5 (-9 / 2) (5 / 2) (x := 2 / 3) (y := 1)
    (u := 2 * K / 3) (v := K) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show (5 : ℝ) * (1 ^ 2 - (2 / 3) ^ 2) + 2 / 3 * (-9 / 2) * (1 ^ 3 - (2 / 3) ^ 3) = 2 / 3 by norm_num] at h
  unfold ko
  linarith

theorem piece_rho {K : ℕ} (hK : 1 ≤ K) :
    ∑ d ∈ Ioc K (2 * K), aOdd d * bNew' K d ≤
      ko * (K : ℝ) ^ 3 * (2 / 3) + pieceM ko 5 1 (-1 / 2) (-1 / 2) * (K : ℝ) ^ 2 * (1 + Real.log K) := by
  have h1 : ∑ d ∈ Ioc K (2 * K), aOdd d * bNew' K d ≤
      ∑ d ∈ Ioc K (2 * K), aOdd d * (1 * K + (-1 / 2) * d + (-1 / 2)) := by
    refine sum_mul_le_of (fun n _ => aOdd_nonneg n) fun d hd ha => ?_
    have hd' := mem_Ioc.mp hd
    have := bNew_odd_rho hK hd'.1 hd'.2 (aOdd_ne ha)
    linarith
  refine h1.trans ?_
  have h := piece_le asym_odd (by positivity) (by norm_num) hK 1 (-1 / 2) (-1 / 2) (x := 1) (y := 2)
    (u := K) (v := 2 * K) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  rw [show (1 : ℝ) * (2 ^ 2 - 1 ^ 2) + 2 / 3 * (-1 / 2) * (2 ^ 3 - 1 ^ 3) = 2 / 3 by norm_num] at h
  unfold ko
  linarith

theorem piece_zero (K : ℕ) : ∑ d ∈ Ioc (2 * K) (4 * K), aOdd d * bNew' K d = 0 := by
  refine Finset.sum_eq_zero fun d hd => ?_
  by_cases h : aOdd d = 0
  · rw [h, zero_mul]
  · rw [bNew_odd_zero (mem_Ioc.mp hd).1 (aOdd_ne h)]; simp

theorem sum_Ioc_sq (k : ℕ) : ∑ j ∈ Ioc 0 k, (j : ℝ) ^ 2 = k * (k + 1) * (2 * k + 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_Ioc_succ_top (by omega), ih]; push_cast; ring

theorem count_odd (k : ℕ) : ∑ j ∈ Ioc 0 k, (if j % 2 = 1 then 1 else 0 : ℕ) = (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih]
    split_ifs <;> omega

theorem piece_tail {K : ℕ} (hK : 1 ≤ K) :
    ∑ d ∈ Ioc 0 (K / 30), aOdd d * bNew' K d ≤ 101 / 18000 * (K : ℝ) ^ 3 + 7 * (K : ℝ) ^ 2 := by
  have hpt : ∀ d ∈ Ioc 0 (K / 30), aOdd d * bNew' K d ≤
      (if d % 2 = 1 then (K : ℝ) ^ 2 / 4 else 0) + (10 * K * d + 18 * (d : ℝ) ^ 2 + 8 * d) / 4 := by
    intro d hd
    have hd' := mem_Ioc.mp hd
    have hd0 : (0 : ℝ) ≤ d := by positivity
    have hK0 : (0 : ℝ) ≤ K := by positivity
    have hr : (0 : ℝ) ≤ (10 * K * d + 18 * (d : ℝ) ^ 2 + 8 * d) / 4 := by positivity
    split_ifs with hodd
    · have hdK : d ≤ K := hd'.2.trans (Nat.div_le_self K 30)
      have h1 := bNew_odd_tail hdK hodd
      have h2 : aOdd d * bNew' K d ≤ d * bNew' K d :=
        mul_le_mul_of_nonneg_right (aOdd_le d) (by positivity)
      linarith
    · have : aOdd d = 0 := by unfold aOdd; rw [if_neg hodd]
      rw [this, zero_mul]; linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  set y := K / 30
  have hc : ∑ d ∈ Ioc 0 y, (if d % 2 = 1 then (K : ℝ) ^ 2 / 4 else 0) =
      (K : ℝ) ^ 2 / 4 * (((y + 1) / 2 : ℕ) : ℝ) := by
    rw [← count_odd y]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have hs : ∑ d ∈ Ioc 0 y, (10 * K * d + 18 * (d : ℝ) ^ 2 + 8 * d) / 4 =
      (10 * (K : ℝ) * ((y : ℝ) * (y + 1) / 2) + 18 * ((y : ℝ) * (y + 1) * (2 * y + 1) / 6) +
        8 * ((y : ℝ) * (y + 1) / 2)) / 4 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_Ioc_id, sum_Ioc_sq]
  rw [Finset.sum_add_distrib, hc, hs]
  have hy2 : (((y + 1) / 2 : ℕ) : ℝ) ≤ ((y : ℝ) + 1) / 2 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : (y + 1) / 2 * 2 ≤ y + 1)
  obtain ⟨y1, -⟩ := frac_bounds K 30 (by norm_num)
  have hY0 : (0 : ℝ) ≤ y := by positivity
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set Y : ℝ := (y : ℝ)
  have hYK : Y ≤ K / 30 := by linarith
  have hY2 : Y ^ 2 ≤ ((K : ℝ) / 30) ^ 2 := pow_le_pow_left₀ hY0 hYK 2
  have hY3 : Y ^ 3 ≤ ((K : ℝ) / 30) ^ 3 := pow_le_pow_left₀ hY0 hYK 3
  have a1 : (K : ℝ) ^ 2 / 4 * (((y + 1) / 2 : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 / 4 * ((Y + 1) / 2) :=
    mul_le_mul_of_nonneg_left hy2 (by positivity)
  have a2 : (K : ℝ) * Y ^ 2 ≤ (K : ℝ) * ((K : ℝ) / 30) ^ 2 := mul_le_mul_of_nonneg_left hY2 (by positivity)
  have a3 : (K : ℝ) * Y ≤ (K : ℝ) * ((K : ℝ) / 30) := mul_le_mul_of_nonneg_left hYK (by positivity)
  have a4 : (K : ℝ) ^ 2 * Y ≤ (K : ℝ) ^ 2 * ((K : ℝ) / 30) := mul_le_mul_of_nonneg_left hYK (by positivity)
  nlinarith

/-- The error constant of the odd part. -/
noncomputable def Codd : ℝ :=
  7 + ∑ q ∈ Ico 2 30, pieceM ko 5 (segα q) (segβ q) (segγ q) + pieceM ko 5 4 (-3) 2 +
    pieceM ko 5 5 (-9 / 2) (5 / 2) + pieceM ko 5 1 (-1 / 2) (-1 / 2)

theorem pieceM_nonneg (κ E α β γ : ℝ) (hκ : 0 ≤ κ) (hE : 0 ≤ E) : 0 ≤ pieceM κ E α β γ := by
  unfold pieceM; positivity

theorem odd_part {K : ℕ} (hK : 1 ≤ K) :
    ∑ d ∈ Ioc 0 (4 * K), aOdd d * bNew' K d ≤
      ko * (K : ℝ) ^ 3 * (2 / 3 + 47 / 108 + ∑ q ∈ Ico 2 30, mqR q + 2 / 3) + 101 / 18000 * (K : ℝ) ^ 3 +
        Codd * (K : ℝ) ^ 2 * (1 + Real.log K) := by
  have e1 := Finset.sum_Ioc_consecutive (fun d => aOdd d * bNew' K d) (Nat.zero_le (K / 30)) (by omega : K / 30 ≤ 4 * K)
  have e2 := Finset.sum_Ioc_consecutive (fun d => aOdd d * bNew' K d) (by omega : K / 30 ≤ K / 2) (by omega : K / 2 ≤ 4 * K)
  have e3 := Finset.sum_Ioc_consecutive (fun d => aOdd d * bNew' K d) (by omega : K / 2 ≤ 2 * K / 3) (by omega : 2 * K / 3 ≤ 4 * K)
  have e4 := Finset.sum_Ioc_consecutive (fun d => aOdd d * bNew' K d) (by omega : 2 * K / 3 ≤ K) (by omega : K ≤ 4 * K)
  have e5 := Finset.sum_Ioc_consecutive (fun d => aOdd d * bNew' K d) (by omega : K ≤ 2 * K) (by omega : 2 * K ≤ 4 * K)
  have tel := (telescope (fun d => aOdd d * bNew' K d) (fun q => K / q) (fun q hq => Nat.div_le_div_left (by omega) (by omega))
    (m := 2) (by norm_num) 30 (by norm_num)).2
  have hseg : ∑ q ∈ Ico 2 30, ∑ d ∈ Ioc (K / (q + 1)) (K / q), aOdd d * bNew' K d ≤
      ∑ q ∈ Ico 2 30, (ko * (K : ℝ) ^ 3 * mqR q +
        pieceM ko 5 (segα q) (segβ q) (segγ q) * (K : ℝ) ^ 2 * (1 + Real.log K)) :=
    Finset.sum_le_sum fun q hq => seg_le hK (by have := (mem_Ico.mp hq).1; omega)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul] at hseg
  have pt := piece_tail hK
  have pB := piece_B1 hK
  have pW := piece_W hK
  have pr := piece_rho hK
  have pz := piece_zero K
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hlog := Real.log_natCast_nonneg K
  have h7 : 7 * (K : ℝ) ^ 2 ≤ 7 * (K : ℝ) ^ 2 * (1 + Real.log K) := by nlinarith
  rw [← e1, ← e2, ← e3, ← e4, ← e5, tel]
  unfold Codd
  linarith

end LucasB.Cost
