module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasB.Statements
public import LucasB.Cost.Cyclo
public import LucasB.Cost.Even
public import LucasB.Cost.OddSum

@[expose] public section

/-!
# [P] Proposition 6.5 in the frozen form `CostNew b`

`log C_K(b) ≤ (1055/1000) K³ log b + C K² (1 + log K)²`.

* `T_split`: `∑_d b_{K,d} φ(d) = b_{K,1} + ∑_{d odd} φ(d) b′_{K,d} + ∑_{e ≤ 2K} φ(2e) b_{K,2e}`;
* `cubic_const`: `(4/π²)(21/16) + (2/π²)(2/3 + 47/108 + ∑_{q<30} mqR q + 2/3) + 101/18000 ≤ 1055/1000`
  (the left side is `≤ 1.05236`, using `π² > 9.8696`);
* `T_le`: `∑_d b_{K,d} φ(d) ≤ (1055/1000) K³ + C_T K² (1 + log K)`;
* `costNew`.
-/

open Polynomial Finset

namespace LucasB.Cost

open LucasInd

theorem sum_parity (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Ioc 0 (2 * N), f d = ∑ e ∈ Ioc 0 N, f (2 * e) + ∑ e ∈ Ioc 0 N, f (2 * e - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_Ioc_succ_top (by omega),
      Finset.sum_Ioc_succ_top (by omega), ih, Finset.sum_Ioc_succ_top (by omega),
      Finset.sum_Ioc_succ_top (by omega), show 2 * (N + 1) - 1 = 2 * N + 1 by omega,
      show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
    ring

theorem T_split {K : ℕ} (hK : 1 ≤ K) :
    ∑ d ∈ Icc 1 (4 * K), (bNew K d : ℝ) * Nat.totient d =
      bNew K 1 + ∑ d ∈ Ioc 0 (4 * K), aOdd d * bNew' K d +
        ∑ e ∈ Ioc 0 (2 * K), (Nat.totient (2 * e) : ℝ) * bNew K (2 * e) := by
  have hI : Icc 1 (4 * K) = Ioc 0 (4 * K) := by ext d; simp only [mem_Icc, mem_Ioc]; omega
  rw [hI]
  have hpt : ∀ d ∈ Ioc 0 (4 * K), (bNew K d : ℝ) * Nat.totient d =
      (if d = 1 then (bNew K 1 : ℝ) else 0) + aOdd d * bNew' K d +
        (if d % 2 = 0 then (Nat.totient d : ℝ) * bNew K d else 0) := by
    intro d hd
    unfold aOdd bNew'
    by_cases h1 : d = 1
    · subst h1; simp
    · by_cases h2 : d % 2 = 0
      · simp [h1, h2]; ring
      · rw [if_neg h1, if_neg h1, if_pos (by omega), if_neg h2]; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Ioc 0 (4 * K)) 1, if_pos (mem_Ioc.mpr ⟨by norm_num, by omega⟩),
    show 4 * K = 2 * (2 * K) by ring,
    sum_parity (fun d => if d % 2 = 0 then (Nat.totient d : ℝ) * bNew K d else 0) (2 * K)]
  have h1 : ∑ e ∈ Ioc 0 (2 * K), (if (2 * e) % 2 = 0 then (Nat.totient (2 * e) : ℝ) * bNew K (2 * e) else 0) =
      ∑ e ∈ Ioc 0 (2 * K), (Nat.totient (2 * e) : ℝ) * bNew K (2 * e) :=
    Finset.sum_congr rfl fun e _ => by rw [if_pos (by omega)]
  have h2 : ∑ e ∈ Ioc 0 (2 * K),
      (if (2 * e - 1) % 2 = 0 then (Nat.totient (2 * e - 1) : ℝ) * bNew K (2 * e - 1) else 0) = 0 :=
    Finset.sum_eq_zero fun e he => by rw [if_neg (by have := (mem_Ioc.mp he).1; omega)]
  rw [h1, h2, add_zero]

theorem cubic_const :
    ke * (21 / 16) + ko * (2 / 3 + 47 / 108 + ∑ q ∈ Ico 2 30, mqR q + 2 / 3) + 101 / 18000 ≤
      1055 / 1000 := by
  have hs : ∑ q ∈ Ico 2 30, mqR q ≤ 48247 / 62500 := by
    simp only [mqR_eq]
    rw [← Rat.cast_sum]
    calc ((∑ q ∈ Ico 2 30, mqQ q : ℚ) : ℝ) ≤ ((48247 / 62500 : ℚ) : ℝ) := Rat.cast_le.mpr sum_mqQ_le
      _ = 48247 / 62500 := by norm_num
  have hpi := pi_sq_gt
  have hpi0 : 0 < Real.pi ^ 2 := by positivity
  set X := 2 / 3 + 47 / 108 + ∑ q ∈ Ico 2 30, mqR q + 2 / 3 with hXdef
  have hX : (4 * (21 / 16) + 2 * X) / Real.pi ^ 2 ≤ 1055 / 1000 - 101 / 18000 := by
    rw [div_le_iff₀ hpi0]; rw [hXdef]; nlinarith
  have e : ke * (21 / 16) + ko * X = (4 * (21 / 16) + 2 * X) / Real.pi ^ 2 := by
    unfold ke ko; field_simp
  linarith

/-- The error constant of `∑_d b_{K,d} φ(d)`. -/
noncomputable def CT : ℝ := 13 + Ceven + Codd

theorem CT_nonneg : 0 ≤ CT := by
  have h1 : 0 ≤ Ceven := by
    unfold Ceven
    have := pieceM_nonneg ke 5 3 0 0 (by unfold ke; positivity) (by norm_num)
    have := pieceM_nonneg ke 5 4 (-4) 3 (by unfold ke; positivity) (by norm_num)
    linarith
  have h2 : 0 ≤ Codd := by
    unfold Codd
    have := Finset.sum_nonneg fun q (_ : q ∈ Ico 2 30) =>
      pieceM_nonneg ko 5 (segα q) (segβ q) (segγ q) ko_nonneg (by norm_num)
    have := pieceM_nonneg ko 5 4 (-3) 2 ko_nonneg (by norm_num)
    have := pieceM_nonneg ko 5 5 (-9 / 2) (5 / 2) ko_nonneg (by norm_num)
    have := pieceM_nonneg ko 5 1 (-1 / 2) (-1 / 2) ko_nonneg (by norm_num)
    linarith
  unfold CT; linarith

theorem T_le {K : ℕ} (hK : 1 ≤ K) :
    ∑ d ∈ Icc 1 (4 * K), (bNew K d : ℝ) * Nat.totient d ≤
      1055 / 1000 * (K : ℝ) ^ 3 + CT * (K : ℝ) ^ 2 * (1 + Real.log K) := by
  rw [T_split hK]
  have h1 := bNew_one_le K hK
  have c1 : ((bNew K 1 : ℕ) : ℝ) ≤ ((13 * K ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at c1
  have he := even_part hK
  have ho := odd_part hK
  have hc := cubic_const
  have hK3 : (0 : ℝ) ≤ (K : ℝ) ^ 3 := by positivity
  have hlog := Real.log_natCast_nonneg K
  have h13 : 13 * (K : ℝ) ^ 2 ≤ 13 * (K : ℝ) ^ 2 * (1 + Real.log K) := by nlinarith [sq_nonneg (K : ℝ)]
  have hmain : ke * (K : ℝ) ^ 3 * (21 / 16) +
      ko * (K : ℝ) ^ 3 * (2 / 3 + 47 / 108 + ∑ q ∈ Ico 2 30, mqR q + 2 / 3) + 101 / 18000 * (K : ℝ) ^ 3 ≤
      1055 / 1000 * (K : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hc hK3
    linarith
  unfold CT
  linarith

/-- **[P] Proposition 6.5** (frozen form `CostNew`), cubic constant `1055/1000`. -/
theorem costNew {b : ℕ} (hb : 2 ≤ b) : CostNew b := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hlb : 0 < Real.log b := Real.log_pos hb1
  refine ⟨Real.log b * CT + 192, fun K hK => ?_⟩
  have h1 := log_aeval_le hb K
  have h2 := T_le hK
  have h3 := sum_bNew_le K hK
  have hlog := Real.log_natCast_nonneg K
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  have hL1 : (1 + Real.log K) ≤ (1 + Real.log K) ^ 2 := by nlinarith
  have hL : (K : ℝ) ^ 2 * (1 + Real.log K) ≤ (K : ℝ) ^ 2 * (1 + Real.log K) ^ 2 :=
    mul_le_mul_of_nonneg_left hL1 hK2
  have hCT := CT_nonneg
  have a1 : Real.log b * ∑ d ∈ Icc 1 (4 * K), (bNew K d : ℝ) * Nat.totient d ≤
      Real.log b * (1055 / 1000 * (K : ℝ) ^ 3 + CT * (K : ℝ) ^ 2 * (1 + Real.log K)) :=
    mul_le_mul_of_nonneg_left h2 hlb.le
  have a2 : Real.log b * CT * ((K : ℝ) ^ 2 * (1 + Real.log K)) ≤
      Real.log b * CT * ((K : ℝ) ^ 2 * (1 + Real.log K) ^ 2) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  have a3 : 192 * ((K : ℝ) ^ 2 * (1 + Real.log K)) ≤ 192 * ((K : ℝ) ^ 2 * (1 + Real.log K) ^ 2) :=
    mul_le_mul_of_nonneg_left hL (by norm_num)
  calc Real.log (aeval (b : ℝ) (CKnew K)) ≤ _ := h1
    _ ≤ _ := by nlinarith

end LucasB.Cost
