module

public import QChi3.Cost.PartB
public import QChi3.Cost.Cyclo

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

-- Pattern of telaviv/lucas-b-irrationality, LucasB/Cost/CostNew.lean and Bounds.lean (`sum_bNew_le`) (same authors, same Mathlib
-- v4.35.0). Changes: the split `d = 3e` / `3 ∤ d`, the constant `138/100`, and our own weights.

/-!
# [P] Lemma 6 in the frozen form `Cost b`

`log C_K(b) ≤ (138/100) K³ log b + C K² (1 + log K)²`, with `C_K(b) = ∏_{d ≤ 6K} Φ_d(b)^{Ē(d)}`, `M = ⌊7K/8⌋`.

* `T_split`: `∑_d φ(d) Ē(d) = ∑_{3 ∤ d} φ(d) Ē(d) + ∑_e φ(3e) Ē(3e)`;
* `cubic_const`: `(343/512)(κ_A X_A + κ_B X_B + 989/96000 + 3/80) + κ_B · 243/512 ≤ 1.38`
  (the left side is `≤ 1.35918`, using `π² > 9.8696`; [P]'s sharp value is `C(7/8) = 1.3412884`);
* `T_le`: `∑_d φ(d) Ē(d) ≤ (138/100) K³ + C_T K² (1 + log K)`;
* `sum_Ebar_le`: `∑_d Ē(d) ≤ 100 K² (1 + log K)`;
* `cost`.
-/

open Finset

namespace QChi3.Cost

theorem sum_split3 (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Ioc 0 (3 * N), f d =
      ∑ d ∈ Ioc 0 (3 * N), (if d % 3 ≠ 0 then f d else 0) + ∑ e ∈ Ioc 0 N, f (3 * e) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : (3 * N + 1) % 3 ≠ 0 := by omega
    have h2 : (3 * N + 1 + 1) % 3 ≠ 0 := by omega
    have h3 : ¬ ((3 * N + 1 + 1 + 1) % 3 ≠ 0) := by omega
    rw [show 3 * (N + 1) = 3 * N + 1 + 1 + 1 by ring, Finset.sum_Ioc_succ_top (by omega),
      Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega), ih,
      Finset.sum_Ioc_succ_top (by omega : 0 ≤ 3 * N + 1 + 1), Finset.sum_Ioc_succ_top (by omega : 0 ≤ 3 * N + 1),
      Finset.sum_Ioc_succ_top (by omega : 0 ≤ 3 * N), Finset.sum_Ioc_succ_top (by omega : 0 ≤ N),
      if_pos h1, if_pos h2, if_neg h3, show 3 * (N + 1) = 3 * N + 1 + 1 + 1 by ring]
    ring

theorem T_split (K M : ℕ) :
    ∑ d ∈ Icc 1 (6 * K), (Ebar K M d : ℝ) * Nat.totient d =
      ∑ d ∈ Ioc 0 (6 * K), aA d * Ebar K M d +
        ∑ e ∈ Ioc 0 (2 * K), (Nat.totient (3 * e) : ℝ) * Ebar K M (3 * e) := by
  have hI : Icc 1 (6 * K) = Ioc 0 (3 * (2 * K)) := by ext d; simp only [mem_Icc, mem_Ioc]; omega
  rw [hI, sum_split3, show 3 * (2 * K) = 6 * K by ring]
  congr 1
  · refine Finset.sum_congr rfl fun d _ => ?_
    unfold aA; split_ifs <;> ring
  · exact Finset.sum_congr rfl fun e _ => by ring

theorem partB_split {K M : ℕ} :
    ∑ e ∈ Ioc 0 (2 * K), (Nat.totient (3 * e) : ℝ) * Ebar K M (3 * e) =
      ∑ e ∈ Ioc 0 (2 * K), (Nat.totient (3 * e) : ℝ) * WB M e +
        ∑ e ∈ Ioc 0 (2 * K), (Nat.totient (3 * e) : ℝ) * rhoB K M e := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Ebar_three (mem_Ioc.mp he).1]; push_cast; ring

/-! ### The constant -/

theorem XA_le : ∑ q ∈ Ico 2 20, mAR q ≤ 5504 / 10000 := by
  simp only [mAR_eq]
  rw [← Rat.cast_sum]
  calc ((∑ q ∈ Ico 2 20, mAQ q : ℚ) : ℝ) ≤ ((5504 / 10000 : ℚ) : ℝ) := Rat.cast_le.mpr sum_mAQ_le
    _ = 5504 / 10000 := by norm_num

theorem XA_nonneg : 0 ≤ ∑ q ∈ Ico 2 20, mAR q := by
  simp only [mAR_eq]
  rw [← Rat.cast_sum]
  exact_mod_cast sum_mAQ_nonneg

theorem XB_le : ∑ q ∈ Ico 2 20, mBR q ≤ 1134 / 10000 := by
  simp only [mBR_eq]
  rw [← Rat.cast_sum]
  calc ((∑ q ∈ Ico 2 20, mBQ q : ℚ) : ℝ) ≤ ((1134 / 10000 : ℚ) : ℝ) := Rat.cast_le.mpr sum_mBQ_le
    _ = 1134 / 10000 := by norm_num

theorem XB_nonneg : 0 ≤ ∑ q ∈ Ico 2 20, mBR q := by
  simp only [mBR_eq]
  rw [← Rat.cast_sum]
  exact_mod_cast sum_mBQ_nonneg

theorem kA_le : kA ≤ 22798 / 100000 := by
  have := pi_sq_gt
  unfold kA; rw [div_le_iff₀ (by positivity)]; nlinarith

theorem kB_le' : kB ≤ 68392 / 100000 := by
  have := pi_sq_gt
  unfold kB; rw [div_le_iff₀ (by positivity)]; nlinarith

theorem cubic_const :
    343 / 512 * (kA * (∑ q ∈ Ico 2 20, mAR q + 161 / 288 + 193 / 288 + 40 / 9) +
      kB * ∑ q ∈ Ico 2 20, mBR q + 989 / 96000 + 3 / 80) + kB * (243 / 512) ≤ 138 / 100 := by
  have hA := XA_le
  have hA0 := XA_nonneg
  have hB := XB_le
  have hB0 := XB_nonneg
  have ka := kA_le
  have kb := kB_le'
  have ka0 := kA_nonneg
  have kb0 := kB_nonneg
  set XA := ∑ q ∈ Ico 2 20, mAR q + 161 / 288 + 193 / 288 + 40 / 9 with hXA
  set XB := ∑ q ∈ Ico 2 20, mBR q
  have hXA' : XA ≤ 5504 / 10000 + 161 / 288 + 193 / 288 + 40 / 9 := by rw [hXA]; linarith
  have hXA0 : 0 ≤ XA := by rw [hXA]; linarith
  have p1 : kA * XA ≤ 22798 / 100000 * (5504 / 10000 + 161 / 288 + 193 / 288 + 40 / 9) :=
    mul_le_mul ka hXA' hXA0 (by norm_num)
  have p2 : kB * XB ≤ 68392 / 100000 * (1134 / 10000) := mul_le_mul kb hB hB0 (by norm_num)
  nlinarith

/-- The error constant of `∑_d φ(d) Ē(d)`. -/
noncomputable def CT : ℝ := CA + CB + pieceM kB 7 (9 / 8) (-1) 0

theorem CT_nonneg : 0 ≤ CT := by
  have := CA_nonneg
  have := CB_nonneg
  have := pieceM_nonneg kB 7 (9 / 8) (-1) 0 kB_nonneg (by norm_num)
  unfold CT; linarith

theorem Ebar_one_zero : ∀ d ∈ Icc 1 (6 * 1), Ebar 1 (Mk 1) d = 0 := by decide

theorem T_le {K : ℕ} (hK : 1 ≤ K) :
    ∑ d ∈ Icc 1 (6 * K), (Ebar K (Mk K) d : ℝ) * Nat.totient d ≤
      138 / 100 * (K : ℝ) ^ 3 + CT * (K : ℝ) ^ 2 * (1 + Real.log K) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hlogK := Real.log_natCast_nonneg K
  have hCT := CT_nonneg
  rcases Nat.lt_or_ge K 2 with hK2 | hK2
  · obtain rfl : K = 1 := by omega
    rw [Finset.sum_eq_zero fun d hd => by rw [Ebar_one_zero d hd]; simp]
    norm_num
    linarith
  set M := Mk K with hMdef
  have hM : 1 ≤ M := by rw [hMdef]; unfold Mk; omega
  have hMK : M ≤ K := by rw [hMdef]; unfold Mk; omega
  have h8 : 8 * M ≤ 7 * K := by rw [hMdef]; unfold Mk; omega
  rw [T_split, partB_split]
  have hA := partA (K := K) hM (by omega)
  have hBW := partBW (K := K) hM (by omega)
  have hBr := partBrho hK
  have hc := cubic_const
  set XA := ∑ q ∈ Ico 2 20, mAR q + 161 / 288 + 193 / 288 + 40 / 9 with hXA
  set XB := ∑ q ∈ Ico 2 20, mBR q with hXB
  have hbr : 0 ≤ kA * XA + kB * XB + 989 / 96000 + 3 / 80 := by
    have := XA_nonneg; have := XB_nonneg; have := kA_nonneg; have := kB_nonneg
    have : 0 ≤ XA := by rw [hXA]; linarith
    positivity
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hMr : (M : ℝ) ≤ 7 / 8 * K := by
    have : ((8 * M : ℕ) : ℝ) ≤ ((7 * K : ℕ) : ℝ) := by exact_mod_cast h8
    push_cast at this; linarith
  have hM3 : (M : ℝ) ^ 3 ≤ 343 / 512 * (K : ℝ) ^ 3 := by
    calc (M : ℝ) ^ 3 ≤ (7 / 8 * (K : ℝ)) ^ 3 := pow_le_pow_left₀ hM0 hMr 3
      _ = _ := by ring
  have key : (kA * XA + kB * XB + 989 / 96000 + 3 / 80) * (M : ℝ) ^ 3 ≤
      (kA * XA + kB * XB + 989 / 96000 + 3 / 80) * (343 / 512 * (K : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_left hM3 hbr
  have hK3 : (0 : ℝ) ≤ (K : ℝ) ^ 3 := by positivity
  have key2 := mul_le_mul_of_nonneg_left hc hK3
  have hMK' : (M : ℝ) ≤ K := by exact_mod_cast hMK
  have hlogM : Real.log M ≤ Real.log K := Real.log_le_log (by exact_mod_cast hM) hMK'
  have hlogM0 := Real.log_natCast_nonneg M
  have hML : (M : ℝ) ^ 2 * (1 + Real.log M) ≤ (K : ℝ) ^ 2 * (1 + Real.log K) := by
    have : (M : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ hM0 hMK' 2
    exact mul_le_mul this (by linarith) (by linarith) (by positivity)
  have eA := mul_le_mul_of_nonneg_left hML CA_nonneg
  have eB := mul_le_mul_of_nonneg_left hML CB_nonneg
  unfold CT
  linarith

/-! ### The number of factors -/

theorem sum_Ebar_le {K M : ℕ} (hK : 1 ≤ K) (hMK : M ≤ K) :
    ∑ d ∈ Icc 1 (6 * K), (Ebar K M d : ℝ) ≤ 100 * (K : ℝ) ^ 2 * (1 + Real.log K) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hlog := Real.log_natCast_nonneg K
  have hpt : ∀ d ∈ Icc 1 (6 * K), (Ebar K M d : ℝ) ≤ (K : ℝ) ^ 2 * (1 / d) + 15 * K := by
    intro d hd
    have hd1 := (mem_Icc.mp hd).1
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd1
    have hc := Ebar_count (K := K) (M := M) hK hMK hd1
    have c : ((d * Ebar K M d : ℕ) : ℝ) ≤ ((K ^ 2 + 15 * K * d : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at c
    have e : (K : ℝ) ^ 2 * (1 / d) + 15 * K = ((K : ℝ) ^ 2 + 15 * K * d) / d := by field_simp
    rw [e, le_div_iff₀ hdr]
    nlinarith [c]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul]
  have hh : ∑ d ∈ Icc 1 (6 * K), (1 : ℝ) / d ≤ 1 + Real.log ((6 * K : ℕ) : ℝ) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Finset.Icc_add_one_left_eq_Ioc]; exact sum_inv_le_log _
  have hl6 : Real.log ((6 * K : ℕ) : ℝ) ≤ 3 + Real.log K := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity)]
    have : Real.log 6 < 3 := by
      have h2 := Real.log_two_lt_d9
      have h68 : Real.log 6 < Real.log 8 := Real.log_lt_log (by norm_num) (by norm_num)
      have h8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
      linarith
    linarith
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  have h5 : (K : ℝ) ^ 2 * ∑ d ∈ Icc 1 (6 * K), (1 : ℝ) / d ≤ (K : ℝ) ^ 2 * (4 + Real.log K) :=
    mul_le_mul_of_nonneg_left (by linarith) hK2
  push_cast
  nlinarith [mul_nonneg hK2 hlog]

/-! ### The theorem -/

/-- **[P] Lemma 6** (frozen form `Cost`), cubic constant `138/100`. -/
theorem cost {b : ℕ} (hb : 2 ≤ b) : Cost b := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hlb : 0 < Real.log b := Real.log_pos hb1
  refine ⟨Real.log b * CT + 200, fun K hK => ?_⟩
  have h1 := log_CK_le hb K (Mk K)
  have h2 := T_le hK
  have h3 := sum_Ebar_le (M := Mk K) hK (by unfold Mk; omega)
  have hlog := Real.log_natCast_nonneg K
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  have hL1 : (1 + Real.log K) ≤ (1 + Real.log K) ^ 2 := by nlinarith
  have hL : (K : ℝ) ^ 2 * (1 + Real.log K) ≤ (K : ℝ) ^ 2 * (1 + Real.log K) ^ 2 :=
    mul_le_mul_of_nonneg_left hL1 hK2
  have hCT := CT_nonneg
  have a1 : Real.log b * ∑ d ∈ Icc 1 (6 * K), (Ebar K (Mk K) d : ℝ) * Nat.totient d ≤
      Real.log b * (138 / 100 * (K : ℝ) ^ 3 + CT * (K : ℝ) ^ 2 * (1 + Real.log K)) :=
    mul_le_mul_of_nonneg_left h2 hlb.le
  have a2 : Real.log b * CT * ((K : ℝ) ^ 2 * (1 + Real.log K)) ≤
      Real.log b * CT * ((K : ℝ) ^ 2 * (1 + Real.log K) ^ 2) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  have a3 : 200 * ((K : ℝ) ^ 2 * (1 + Real.log K)) ≤ 200 * ((K : ℝ) ^ 2 * (1 + Real.log K) ^ 2) :=
    mul_le_mul_of_nonneg_left hL (by norm_num)
  linarith

end QChi3.Cost
