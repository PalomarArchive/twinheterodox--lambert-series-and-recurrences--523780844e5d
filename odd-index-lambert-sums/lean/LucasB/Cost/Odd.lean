module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasB.Cost.Bounds
public import LucasB.Cost.Piece
public import LucasB.Cost.Numeric

@[expose] public section

/-!
# The odd part `∑_{d odd} φ(d) b′_{K,d}` ([P] Prop 6.5(ii), odd `d`)

Pieces of `(0, 4K]` (with `κ = 2/π²`, `a = φ·[odd]`):
* tail `(0, K/30]`: trivial bound `φ(d) ≤ d` and `d·b ≤ (K² + 10Kd + 18d² + 8d)/4`; total `≤ (101/18000) K³ + 7K²`;
* segments `(K/(q+1), K/q]`, `2 ≤ q < 30`: weight `B` (chord of `c̃`), main term `κK³ mqR q`;
* `(K/2, 2K/3]`: `B = 4K − 3d + 2`, main `47/108`; `(2K/3, K]`: `W + ρ ≤ 5K − 9d/2 + 5/2`, main `2/3`
  (the minimum in `F_o` switches at `x = 2/3` on the first segment);
* `(K, 2K]`: `ρ = K − (d+1)/2`, main `2/3`; `(2K, 4K]`: nothing.
-/

open Finset

namespace LucasB.Cost

open LucasInd

theorem aOdd_nonneg (n : ℕ) : 0 ≤ aOdd n := by unfold aOdd; split_ifs <;> positivity

theorem aOdd_ne {n : ℕ} (h : aOdd n ≠ 0) : n % 2 = 1 := by
  unfold aOdd at h; split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

theorem aOdd_le (n : ℕ) : aOdd n ≤ n := by
  unfold aOdd; split_ifs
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

/-- The constant `κ_o = 2/π²`. -/
noncomputable def ko : ℝ := 2 / Real.pi ^ 2

theorem ko_nonneg : 0 ≤ ko := by unfold ko; positivity

noncomputable def segα (q : ℕ) : ℝ := (cT (q + 1) : ℝ) - cT q
noncomputable def segβ (q : ℕ) : ℝ := ((q : ℝ) + 1) * cT q - q * cT (q + 1)
noncomputable def segγ (q : ℕ) : ℝ := (cT' q : ℝ) - cT q

/-- The main term of segment `q`, as produced by `piece_le`. -/
noncomputable def mqR (q : ℕ) : ℝ :=
  segα q * ((1 / (q : ℝ)) ^ 2 - (1 / ((q + 1 : ℕ) : ℝ)) ^ 2) +
    2 / 3 * segβ q * ((1 / (q : ℝ)) ^ 3 - (1 / ((q + 1 : ℕ) : ℝ)) ^ 3)

theorem mqR_eq (q : ℕ) : mqR q = ((mqQ q : ℚ) : ℝ) := by
  unfold mqR mqQ segα segβ
  simp only [cT_eq_ctv]
  push_cast
  simp only [div_pow, one_pow]

theorem seg_le {K q : ℕ} (hK : 1 ≤ K) (hq : 1 ≤ q) :
    ∑ d ∈ Ioc (K / (q + 1)) (K / q), aOdd d * bNew' K d ≤
      ko * (K : ℝ) ^ 3 * mqR q + pieceM ko 5 (segα q) (segβ q) (segγ q) * (K : ℝ) ^ 2 * (1 + Real.log K) := by
  have h1 : ∑ d ∈ Ioc (K / (q + 1)) (K / q), aOdd d * bNew' K d ≤
      ∑ d ∈ Ioc (K / (q + 1)) (K / q), aOdd d * (segα q * K + segβ q * d + segγ q) := by
    refine sum_mul_le_of (fun n _ => aOdd_nonneg n) fun d hd ha => ?_
    have hd' := mem_Ioc.mp hd
    have := bNew_odd_seg hq hd'.1 hd'.2 (aOdd_ne ha)
    unfold segα segβ segγ; linarith
  refine h1.trans ?_
  obtain ⟨u1, u2⟩ := frac_bounds K (q + 1) (by omega)
  obtain ⟨v1, v2⟩ := frac_bounds K q (by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hxy : 1 / ((q + 1 : ℕ) : ℝ) ≤ 1 / (q : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have hy : 1 / (q : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h := piece_le asym_odd (by positivity) (by norm_num) hK (segα q) (segβ q) (segγ q)
    (Nat.div_le_div_left (by omega) (by omega)) (by positivity) hxy hy u1 u2 v1 v2
  unfold mqR ko
  linarith

theorem cT_one : cT 1 = 1 := by decide
theorem cT_two : cT 2 = 5 := by decide
theorem cT'_one : cT' 1 = 3 := by decide

end LucasB.Cost
