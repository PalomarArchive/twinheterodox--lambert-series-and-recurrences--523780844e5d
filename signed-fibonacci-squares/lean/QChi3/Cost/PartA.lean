module

public import QChi3.Cost.Piece
public import QChi3.Cost.Numeric

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

-- Pattern of telaviv/lucas-b-irrationality, LucasB/Cost/Odd.lean and OddSum.lean (same authors, same Mathlib v4.35.0); the helper
-- lemmas `sum_mul_le_of`, `frac_bounds`, `telescope`, `sum_Ioc_sq` are copied from there unchanged.
-- Changes: the class `3 ∤ d` with density `9/(4π²)`, scale `M`, the weights of `QChi3.Cost.Weights`.

/-!
# Case A: `∑_{3 ∤ d} φ(d) Ē(d)` ([P] §6.1, case A)

Pieces of `(0, 6K]` in `x = d/M` (density `κ_A = 9/(4π²)`, scale `M`):
* tail `(0, M/20]`: `φ(d) ≤ d` and `4dĒ ≤ (M + 3d)²`; total `≤ (989/96000) M³ + M²`;
* segments `(M/(q+1), M/q]`, `2 ≤ q < 20`: chord of `c_A`, main term `κ_A M³ mAR q`;
* `(M/2, 3M/4]`: `2M − d/3 + 1`, main `161/288`; `(3M/4, M]`: `3M − 5d/3 + 2`, main `193/288`;
* `(M, 3M]`: `2M − 2d/3 + 2` (case A1), main `40/9`; `(3M, 6K]`: nothing.
-/

open Finset

namespace QChi3.Cost

theorem aA_nonneg (n : ℕ) : 0 ≤ aA n := by unfold aA; split_ifs <;> positivity

theorem aA_ne {n : ℕ} (h : aA n ≠ 0) : n % 3 ≠ 0 := by
  unfold aA at h; split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

theorem aA_le (n : ℕ) : aA n ≤ n := by
  unfold aA; split_ifs
  · exact_mod_cast Nat.totient_le n
  · positivity

theorem sum_mul_le_of {s : Finset ℕ} {a f w : ℕ → ℝ} (ha : ∀ n ∈ s, 0 ≤ a n)
    (h : ∀ n ∈ s, a n ≠ 0 → f n ≤ w n) : ∑ n ∈ s, a n * f n ≤ ∑ n ∈ s, a n * w n := by
  refine Finset.sum_le_sum fun n hn => ?_
  by_cases h0 : a n = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (h n hn h0) (ha n hn)

theorem frac_bounds (n m : ℕ) (hm : 0 < m) :
    ((n / m : ℕ) : ℝ) ≤ 1 / (m : ℝ) * n ∧ 1 / (m : ℝ) * n ≤ ((n / m : ℕ) : ℝ) + 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [show 1 / (m : ℝ) * n = n / m by ring]
  refine ⟨Nat.cast_div_le, ?_⟩
  rw [div_le_iff₀ hm']
  have h1 : n < m * (n / m + 1) := by
    have := Nat.mod_lt n hm; have := Nat.div_add_mod n m; nlinarith
  have : (n : ℝ) < m * ((n / m : ℕ) + 1) := by exact_mod_cast h1
  linarith

theorem telescope (g : ℕ → ℝ) (F : ℕ → ℕ) (hF : ∀ q, 1 ≤ q → F (q + 1) ≤ F q) {m : ℕ} (hm : 1 ≤ m) :
    ∀ n, m ≤ n → F n ≤ F m ∧
      ∑ d ∈ Ioc (F n) (F m), g d = ∑ q ∈ Ico m n, ∑ d ∈ Ioc (F (q + 1)) (F q), g d := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have h1 := hF n (by omega)
    refine ⟨h1.trans ih.1, ?_⟩
    rw [Finset.sum_Ico_succ_top hmn, ← ih.2, ← Finset.sum_Ioc_consecutive _ h1 ih.1, add_comm]

theorem sum_Ioc_sq (k : ℕ) : ∑ j ∈ Ioc 0 k, (j : ℝ) ^ 2 = k * (k + 1) * (2 * k + 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_Ioc_succ_top (by omega), ih]; push_cast; ring

/-! ### Segments -/

noncomputable def sAα (q : ℕ) : ℝ := (cA (q + 1) : ℝ) - cA q
noncomputable def sAβ (q : ℕ) : ℝ := ((q : ℝ) + 1) * cA q - q * cA (q + 1)

/-- The main term of segment `q`, as produced by `piece_le`. -/
noncomputable def mAR (q : ℕ) : ℝ :=
  sAα q * ((1 / (q : ℝ)) ^ 2 - (1 / ((q + 1 : ℕ) : ℝ)) ^ 2) +
    2 / 3 * sAβ q * ((1 / (q : ℝ)) ^ 3 - (1 / ((q + 1 : ℕ) : ℝ)) ^ 3)

theorem mAR_eq (q : ℕ) : mAR q = ((mAQ q : ℚ) : ℝ) := by
  unfold mAR mAQ sAα sAβ
  push_cast
  simp only [div_pow, one_pow]

theorem lt_of_seg {M q d : ℕ} (hq : 2 ≤ q) (h1 : M / (q + 1) < d) (h2 : d ≤ M / q) : d < M := by
  obtain ⟨-, hd, -, hdq⟩ := div_eq_of_seg (by omega) h1 h2
  have : d * 2 ≤ d * q := Nat.mul_le_mul_left d hq
  omega

theorem segA_le (K : ℕ) {M q : ℕ} (hM : 1 ≤ M) (hq : 2 ≤ q) :
    ∑ d ∈ Ioc (M / (q + 1)) (M / q), aA d * Ebar K M d ≤
      kA * (M : ℝ) ^ 3 * mAR q + pieceM kA 7 (sAα q) (sAβ q) 0 * (M : ℝ) ^ 2 * (1 + Real.log M) := by
  have h1 : ∑ d ∈ Ioc (M / (q + 1)) (M / q), aA d * Ebar K M d ≤
      ∑ d ∈ Ioc (M / (q + 1)) (M / q), aA d * (sAα q * M + sAβ q * d + 0) := by
    refine sum_mul_le_of (fun n _ => aA_nonneg n) fun d hd ha => ?_
    have hd' := mem_Ioc.mp hd
    have := EbarA_seg (K := K) (by omega) hd'.1 hd'.2 (aA_ne ha) (lt_of_seg hq hd'.1 hd'.2)
    unfold sAα sAβ; linarith
  refine h1.trans ?_
  obtain ⟨u1, u2⟩ := frac_bounds M (q + 1) (by omega)
  obtain ⟨v1, v2⟩ := frac_bounds M q (by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hxy : 1 / ((q + 1 : ℕ) : ℝ) ≤ 1 / (q : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have hy : 1 / (q : ℝ) ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h := piece_le asym_A kA_nonneg (by norm_num) hM (sAα q) (sAβ q) 0
    (Nat.div_le_div_left (by omega) (by omega)) (by positivity) hxy hy u1 u2 v1 v2
  unfold mAR
  linarith

/-! ### The pieces `x ≥ 1/2` -/

theorem pieceA1 (K : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∑ d ∈ Ioc (M / 2) (3 * M / 4), aA d * Ebar K M d ≤
      kA * (M : ℝ) ^ 3 * (161 / 288) + pieceM kA 7 2 (-1 / 3) 1 * (M : ℝ) ^ 2 * (1 + Real.log M) := by
  have h1 : ∑ d ∈ Ioc (M / 2) (3 * M / 4), aA d * Ebar K M d ≤
      ∑ d ∈ Ioc (M / 2) (3 * M / 4), aA d * (2 * M + (-1 / 3) * d + 1) := by
    refine sum_mul_le_of (fun n _ => aA_nonneg n) fun d hd ha => ?_
    have hd' := mem_Ioc.mp hd
    have := (EbarA_q1 (K := K) (M := M) (aA_ne ha) (by omega) (by omega)).1
    linarith
  refine h1.trans ?_
  obtain ⟨u1, u2⟩ := frac_bounds M 2 (by norm_num)
  obtain ⟨v1, v2⟩ := frac_bounds (3 * M) 4 (by norm_num)
  push_cast at u1 u2 v1 v2
  have h := piece_le asym_A kA_nonneg (by norm_num) hM 2 (-1 / 3) 1 (x := 1 / 2) (y := 3 / 4)
    (u := M / 2) (v := 3 * M / 4) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show (2 : ℝ) * ((3 / 4) ^ 2 - (1 / 2) ^ 2) + 2 / 3 * (-1 / 3) * ((3 / 4) ^ 3 - (1 / 2) ^ 3) = 161 / 288
    by norm_num] at h
  linarith

theorem pieceA2 (K : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∑ d ∈ Ioc (3 * M / 4) M, aA d * Ebar K M d ≤
      kA * (M : ℝ) ^ 3 * (193 / 288) + pieceM kA 7 3 (-5 / 3) 2 * (M : ℝ) ^ 2 * (1 + Real.log M) := by
  have h1 : ∑ d ∈ Ioc (3 * M / 4) M, aA d * Ebar K M d ≤
      ∑ d ∈ Ioc (3 * M / 4) M, aA d * (3 * M + (-5 / 3) * d + 2) := by
    refine sum_mul_le_of (fun n _ => aA_nonneg n) fun d hd ha => ?_
    have hd' := mem_Ioc.mp hd
    rcases Nat.lt_or_ge d M with hlt | hge
    · have := (EbarA_q1 (K := K) (M := M) (aA_ne ha) (by omega) hlt).2
      linarith
    · have hdM : d = M := le_antisymm hd'.2 hge
      have := EbarA_big_real (K := K) (by omega) (aA_ne ha) hge (by omega)
      rw [hdM] at this ⊢
      linarith
  refine h1.trans ?_
  obtain ⟨u1, u2⟩ := frac_bounds (3 * M) 4 (by norm_num)
  push_cast at u1 u2
  have h := piece_le asym_A kA_nonneg (by norm_num) hM 3 (-5 / 3) 2 (x := 3 / 4) (y := 1)
    (u := 3 * M / 4) (v := M) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show (3 : ℝ) * (1 ^ 2 - (3 / 4) ^ 2) + 2 / 3 * (-5 / 3) * (1 ^ 3 - (3 / 4) ^ 3) = 193 / 288
    by norm_num] at h
  linarith

theorem pieceA3 (K : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∑ d ∈ Ioc M (3 * M), aA d * Ebar K M d ≤
      kA * (M : ℝ) ^ 3 * (40 / 9) + pieceM kA 7 2 (-2 / 3) 2 * (M : ℝ) ^ 2 * (1 + Real.log M) := by
  have h1 : ∑ d ∈ Ioc M (3 * M), aA d * Ebar K M d ≤
      ∑ d ∈ Ioc M (3 * M), aA d * (2 * M + (-2 / 3) * d + 2) := by
    refine sum_mul_le_of (fun n _ => aA_nonneg n) fun d hd ha => ?_
    have hd' := mem_Ioc.mp hd
    have := EbarA_big_real (K := K) (by omega) (aA_ne ha) hd'.1.le hd'.2
    linarith
  refine h1.trans ?_
  have h := piece_le asym_A kA_nonneg (by norm_num) hM 2 (-2 / 3) 2 (x := 1) (y := 3)
    (u := M) (v := 3 * M) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  rw [show (2 : ℝ) * (3 ^ 2 - 1 ^ 2) + 2 / 3 * (-2 / 3) * (3 ^ 3 - 1 ^ 3) = 40 / 9 by norm_num] at h
  linarith

theorem pieceA4 (K M : ℕ) : ∑ d ∈ Ioc (3 * M) (6 * K), aA d * Ebar K M d = 0 := by
  refine Finset.sum_eq_zero fun d hd => ?_
  by_cases h : aA d = 0
  · rw [h, zero_mul]
  · rw [EbarA_zero (aA_ne h) (mem_Ioc.mp hd).1]; simp

/-! ### The tail `x ≤ 1/20` -/

theorem count_three (k : ℕ) : ∑ j ∈ Ioc 0 k, (if j % 3 ≠ 0 then 1 else 0 : ℕ) = k - k / 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih]
    split_ifs <;> omega

theorem tailA (K : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∑ d ∈ Ioc 0 (M / 20), aA d * Ebar K M d ≤ 989 / 96000 * (M : ℝ) ^ 3 + (M : ℝ) ^ 2 := by
  have hpt : ∀ d ∈ Ioc 0 (M / 20), aA d * Ebar K M d ≤
      (if d % 3 ≠ 0 then (M : ℝ) ^ 2 / 4 else 0) + (6 * M * d + 9 * (d : ℝ) ^ 2) / 4 := by
    intro d hd
    have hd' := mem_Ioc.mp hd
    have hr : (0 : ℝ) ≤ (6 * M * d + 9 * (d : ℝ) ^ 2) / 4 := by positivity
    split_ifs with h3
    · have hT := EbarA_tail (K := K) (M := M) hd'.1 h3 (by omega)
      have c : ((4 * d * Ebar K M d : ℕ) : ℝ) ≤ (((M + 3 * d) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hT
      push_cast at c
      have h2 : aA d * Ebar K M d ≤ d * Ebar K M d :=
        mul_le_mul_of_nonneg_right (aA_le d) (by positivity)
      nlinarith
    · have : aA d = 0 := by unfold aA; rw [if_neg h3]
      rw [this, zero_mul]; linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  set y := M / 20
  have hc : ∑ d ∈ Ioc 0 y, (if d % 3 ≠ 0 then (M : ℝ) ^ 2 / 4 else 0) =
      (M : ℝ) ^ 2 / 4 * ((y - y / 3 : ℕ) : ℝ) := by
    rw [← count_three y]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have hs : ∑ d ∈ Ioc 0 y, (6 * M * d + 9 * (d : ℝ) ^ 2) / 4 =
      (6 * (M : ℝ) * ((y : ℝ) * (y + 1) / 2) + 9 * ((y : ℝ) * (y + 1) * (2 * y + 1) / 6)) / 4 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_Ioc_id,
      sum_Ioc_sq]
  rw [Finset.sum_add_distrib, hc, hs]
  have hy2 : ((y - y / 3 : ℕ) : ℝ) ≤ (2 * (y : ℝ) + 2) / 3 := by
    rw [le_div_iff₀ (by norm_num)]
    have : (y - y / 3) * 3 ≤ 2 * y + 2 := by omega
    exact_mod_cast this
  obtain ⟨y1, -⟩ := frac_bounds M 20 (by norm_num)
  have hY0 : (0 : ℝ) ≤ y := by positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set Y : ℝ := (y : ℝ)
  have hYM : Y ≤ M / 20 := by linarith
  have hY2 : Y ^ 2 ≤ ((M : ℝ) / 20) ^ 2 := pow_le_pow_left₀ hY0 hYM 2
  have hY3 : Y ^ 3 ≤ ((M : ℝ) / 20) ^ 3 := pow_le_pow_left₀ hY0 hYM 3
  have a1 : (M : ℝ) ^ 2 / 4 * ((y - y / 3 : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 / 4 * ((2 * Y + 2) / 3) :=
    mul_le_mul_of_nonneg_left hy2 (by positivity)
  have a2 : (M : ℝ) * Y ^ 2 ≤ (M : ℝ) * ((M : ℝ) / 20) ^ 2 := mul_le_mul_of_nonneg_left hY2 (by positivity)
  have a3 : (M : ℝ) * Y ≤ (M : ℝ) * ((M : ℝ) / 20) := mul_le_mul_of_nonneg_left hYM (by positivity)
  have a4 : (M : ℝ) ^ 2 * Y ≤ (M : ℝ) ^ 2 * ((M : ℝ) / 20) := mul_le_mul_of_nonneg_left hYM (by positivity)
  have a5 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  nlinarith

/-! ### Assembly of case A -/

/-- The error constant of case A. -/
noncomputable def CA : ℝ :=
  1 + ∑ q ∈ Ico 2 20, pieceM kA 7 (sAα q) (sAβ q) 0 + pieceM kA 7 2 (-1 / 3) 1 +
    pieceM kA 7 3 (-5 / 3) 2 + pieceM kA 7 2 (-2 / 3) 2

theorem CA_nonneg : 0 ≤ CA := by
  unfold CA
  have := Finset.sum_nonneg fun q (_ : q ∈ Ico 2 20) =>
    pieceM_nonneg kA 7 (sAα q) (sAβ q) 0 kA_nonneg (by norm_num)
  have := pieceM_nonneg kA 7 2 (-1 / 3) 1 kA_nonneg (by norm_num)
  have := pieceM_nonneg kA 7 3 (-5 / 3) 2 kA_nonneg (by norm_num)
  have := pieceM_nonneg kA 7 2 (-2 / 3) 2 kA_nonneg (by norm_num)
  linarith

theorem partA {K M : ℕ} (hM : 1 ≤ M) (hMK : M ≤ 2 * K) :
    ∑ d ∈ Ioc 0 (6 * K), aA d * Ebar K M d ≤
      kA * (M : ℝ) ^ 3 * (∑ q ∈ Ico 2 20, mAR q + 161 / 288 + 193 / 288 + 40 / 9) +
        989 / 96000 * (M : ℝ) ^ 3 + CA * (M : ℝ) ^ 2 * (1 + Real.log M) := by
  have e1 := Finset.sum_Ioc_consecutive (fun d => aA d * Ebar K M d) (Nat.zero_le (M / 20)) (by omega : M / 20 ≤ 6 * K)
  have e2 := Finset.sum_Ioc_consecutive (fun d => aA d * Ebar K M d) (by omega : M / 20 ≤ M / 2) (by omega : M / 2 ≤ 6 * K)
  have e3 := Finset.sum_Ioc_consecutive (fun d => aA d * Ebar K M d) (by omega : M / 2 ≤ 3 * M / 4) (by omega : 3 * M / 4 ≤ 6 * K)
  have e4 := Finset.sum_Ioc_consecutive (fun d => aA d * Ebar K M d) (by omega : 3 * M / 4 ≤ M) (by omega : M ≤ 6 * K)
  have e5 := Finset.sum_Ioc_consecutive (fun d => aA d * Ebar K M d) (by omega : M ≤ 3 * M) (by omega : 3 * M ≤ 6 * K)
  have tel := (telescope (fun d => aA d * Ebar K M d) (fun q => M / q) (fun q hq => Nat.div_le_div_left (by omega) (by omega))
    (m := 2) (by norm_num) 20 (by norm_num)).2
  have hseg : ∑ q ∈ Ico 2 20, ∑ d ∈ Ioc (M / (q + 1)) (M / q), aA d * Ebar K M d ≤
      ∑ q ∈ Ico 2 20, (kA * (M : ℝ) ^ 3 * mAR q +
        pieceM kA 7 (sAα q) (sAβ q) 0 * (M : ℝ) ^ 2 * (1 + Real.log M)) :=
    Finset.sum_le_sum fun q hq => segA_le K hM (mem_Ico.mp hq).1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul] at hseg
  have pt := tailA K hM
  have p1 := pieceA1 K hM
  have p2 := pieceA2 K hM
  have p3 := pieceA3 K hM
  have p4 := pieceA4 K M
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlog := Real.log_natCast_nonneg M
  have h1 : (M : ℝ) ^ 2 ≤ 1 * (M : ℝ) ^ 2 * (1 + Real.log M) := by nlinarith
  rw [← e1, ← e2, ← e3, ← e4, ← e5, tel]
  unfold CA
  linarith

end QChi3.Cost
