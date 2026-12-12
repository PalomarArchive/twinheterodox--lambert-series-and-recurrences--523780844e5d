module

public import QChi3.Cost.PartA

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

-- Pattern of telaviv/lucas-b-irrationality, LucasB/Cost/Odd.lean, OddSum.lean and Even.lean (same authors, same Mathlib v4.35.0).
-- Changes: the orders `d = 3e` with density `27/(4π²)` for `φ(3e)`; the cluster part at scale `M`, the rank part
-- `ρ_e` at scale `K` with `M = ⌊7K/8⌋`.

/-!
# Case B: `∑_e φ(3e) Ē(3e)` ([P] §6.1, case B)

`Ē(3e) = W_B(e) + ρ_e`.
* `W_B` (density `κ_B = 27/(4π²)`, scale `M`): tail `(0, M/20]` with `φ(3e) ≤ 3e`, `4eW_B ≤ M²` (total
  `≤ (3/80) M³`); segments `2 ≤ q < 20` with the chord of `c_B` (main `κ_B M³ mBR q`); nothing for `e > M/2`.
* `ρ_e ≤ 9K/8 − e` on `(0, 9K/8]` (scale `K`, main `κ_B K³ · 243/512`); `ρ_e = 0` beyond.
-/

open Finset

namespace QChi3.Cost

noncomputable def sBα (q : ℕ) : ℝ := (cB (q + 1) : ℝ) - cB q
noncomputable def sBβ (q : ℕ) : ℝ := ((q : ℝ) + 1) * cB q - q * cB (q + 1)

/-- The main term of segment `q` (case B). -/
noncomputable def mBR (q : ℕ) : ℝ :=
  sBα q * ((1 / (q : ℝ)) ^ 2 - (1 / ((q + 1 : ℕ) : ℝ)) ^ 2) +
    2 / 3 * sBβ q * ((1 / (q : ℝ)) ^ 3 - (1 / ((q + 1 : ℕ) : ℝ)) ^ 3)

theorem mBR_eq (q : ℕ) : mBR q = ((mBQ q : ℚ) : ℝ) := by
  unfold mBR mBQ sBα sBβ
  push_cast
  simp only [div_pow, one_pow]

theorem segB_le {M q : ℕ} (hM : 1 ≤ M) (hq : 2 ≤ q) :
    ∑ e ∈ Ioc (M / (q + 1)) (M / q), (Nat.totient (3 * e) : ℝ) * WB M e ≤
      kB * (M : ℝ) ^ 3 * mBR q + pieceM kB 7 (sBα q) (sBβ q) 0 * (M : ℝ) ^ 2 * (1 + Real.log M) := by
  have h1 : ∑ e ∈ Ioc (M / (q + 1)) (M / q), (Nat.totient (3 * e) : ℝ) * WB M e ≤
      ∑ e ∈ Ioc (M / (q + 1)) (M / q), (Nat.totient (3 * e) : ℝ) * (sBα q * M + sBβ q * e + 0) := by
    refine sum_mul_le_of (fun n _ => by positivity) fun e he _ => ?_
    have he' := mem_Ioc.mp he
    have := WB_seg (by omega) he'.1 he'.2
    unfold sBα sBβ; linarith
  refine h1.trans ?_
  obtain ⟨u1, u2⟩ := frac_bounds M (q + 1) (by omega)
  obtain ⟨v1, v2⟩ := frac_bounds M q (by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hxy : 1 / ((q + 1 : ℕ) : ℝ) ≤ 1 / (q : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have hy : 1 / (q : ℝ) ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h := piece_le asym_three kB_nonneg (by norm_num) hM (sBα q) (sBβ q) 0
    (Nat.div_le_div_left (by omega) (by omega)) (by positivity) hxy hy u1 u2 v1 v2
  unfold mBR
  linarith

theorem tailB {M : ℕ} :
    ∑ e ∈ Ioc 0 (M / 20), (Nat.totient (3 * e) : ℝ) * WB M e ≤ 3 / 80 * (M : ℝ) ^ 3 := by
  have hpt : ∀ e ∈ Ioc 0 (M / 20), (Nat.totient (3 * e) : ℝ) * WB M e ≤ 3 / 4 * (M : ℝ) ^ 2 := by
    intro e he
    have he' := mem_Ioc.mp he
    have hT := WB_tail (M := M) he'.1
    have c : ((4 * e * WB M e : ℕ) : ℝ) ≤ ((M ^ 2 : ℕ) : ℝ) := by exact_mod_cast hT
    push_cast at c
    have ht : (Nat.totient (3 * e) : ℝ) ≤ 3 * e := by exact_mod_cast Nat.totient_le (3 * e)
    have h2 : (Nat.totient (3 * e) : ℝ) * WB M e ≤ 3 * e * WB M e :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    nlinarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  obtain ⟨y1, -⟩ := frac_bounds M 20 (by norm_num)
  have hM0 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := by positivity
  have : ((M / 20 : ℕ) : ℝ) * (3 / 4 * (M : ℝ) ^ 2) ≤ (1 / 20 * M) * (3 / 4 * (M : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right y1 (by positivity)
  nlinarith

theorem zeroB {K M : ℕ} : ∑ e ∈ Ioc (M / 2) (2 * K), (Nat.totient (3 * e) : ℝ) * WB M e = 0 :=
  Finset.sum_eq_zero fun e he => by rw [WB_zero (by have := (mem_Ioc.mp he).1; omega)]; simp

/-- The error constant of the cluster part of case B. -/
noncomputable def CB : ℝ := ∑ q ∈ Ico 2 20, pieceM kB 7 (sBα q) (sBβ q) 0

theorem CB_nonneg : 0 ≤ CB :=
  Finset.sum_nonneg fun q _ => pieceM_nonneg kB 7 (sBα q) (sBβ q) 0 kB_nonneg (by norm_num)

theorem partBW {K M : ℕ} (hM : 1 ≤ M) (hMK : M ≤ 2 * K) :
    ∑ e ∈ Ioc 0 (2 * K), (Nat.totient (3 * e) : ℝ) * WB M e ≤
      kB * (M : ℝ) ^ 3 * ∑ q ∈ Ico 2 20, mBR q + 3 / 80 * (M : ℝ) ^ 3 + CB * (M : ℝ) ^ 2 * (1 + Real.log M) := by
  have e1 := Finset.sum_Ioc_consecutive (fun e => (Nat.totient (3 * e) : ℝ) * WB M e)
    (Nat.zero_le (M / 20)) (by omega : M / 20 ≤ 2 * K)
  have e2 := Finset.sum_Ioc_consecutive (fun e => (Nat.totient (3 * e) : ℝ) * WB M e)
    (by omega : M / 20 ≤ M / 2) (by omega : M / 2 ≤ 2 * K)
  have tel := (telescope (fun e => (Nat.totient (3 * e) : ℝ) * WB M e) (fun q => M / q)
    (fun q hq => Nat.div_le_div_left (by omega) (by omega)) (m := 2) (by norm_num) 20 (by norm_num)).2
  have hseg : ∑ q ∈ Ico 2 20, ∑ e ∈ Ioc (M / (q + 1)) (M / q), (Nat.totient (3 * e) : ℝ) * WB M e ≤
      ∑ q ∈ Ico 2 20, (kB * (M : ℝ) ^ 3 * mBR q +
        pieceM kB 7 (sBα q) (sBβ q) 0 * (M : ℝ) ^ 2 * (1 + Real.log M)) :=
    Finset.sum_le_sum fun q hq => segB_le hM (mem_Ico.mp hq).1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul] at hseg
  have pt := tailB (M := M)
  have pz := zeroB (K := K) (M := M)
  rw [← e1, ← e2, tel, pz]
  unfold CB
  linarith

/-- The rank part, `∑_e φ(3e) ρ_e ≤ κ_B K³ · 243/512 + …`. -/
theorem partBrho {K : ℕ} (hK : 1 ≤ K) :
    ∑ e ∈ Ioc 0 (2 * K), (Nat.totient (3 * e) : ℝ) * rhoB K (Mk K) e ≤
      kB * (K : ℝ) ^ 3 * (243 / 512) + pieceM kB 7 (9 / 8) (-1) 0 * (K : ℝ) ^ 2 * (1 + Real.log K) := by
  have e1 := Finset.sum_Ioc_consecutive (fun e => (Nat.totient (3 * e) : ℝ) * rhoB K (Mk K) e)
    (Nat.zero_le (9 * K / 8)) (by omega : 9 * K / 8 ≤ 2 * K)
  have pz : ∑ e ∈ Ioc (9 * K / 8) (2 * K), (Nat.totient (3 * e) : ℝ) * rhoB K (Mk K) e = 0 :=
    Finset.sum_eq_zero fun e he => by rw [rho_zero (mem_Ioc.mp he).1]; simp
  have h1 : ∑ e ∈ Ioc 0 (9 * K / 8), (Nat.totient (3 * e) : ℝ) * rhoB K (Mk K) e ≤
      ∑ e ∈ Ioc 0 (9 * K / 8), (Nat.totient (3 * e) : ℝ) * (9 / 8 * K + (-1) * e + 0) := by
    refine sum_mul_le_of (fun n _ => by positivity) fun e he _ => ?_
    have he' := mem_Ioc.mp he
    have := rho_le (K := K) (e := e) (by omega)
    linarith
  obtain ⟨v1, v2⟩ := frac_bounds (9 * K) 8 (by norm_num)
  push_cast at v1 v2
  have h := piece_le asym_three kB_nonneg (by norm_num) hK (9 / 8) (-1) 0 (x := 0) (y := 9 / 8)
    (u := 0) (v := 9 * K / 8) (Nat.zero_le _) le_rfl (by norm_num) (by norm_num)
    (by simp) (by simp) (by linarith) (by linarith)
  rw [show (9 / 8 : ℝ) * ((9 / 8) ^ 2 - 0 ^ 2) + 2 / 3 * (-1) * ((9 / 8) ^ 3 - 0 ^ 3) = 243 / 512
    by norm_num] at h
  rw [← e1, pz]
  linarith

end QChi3.Cost
