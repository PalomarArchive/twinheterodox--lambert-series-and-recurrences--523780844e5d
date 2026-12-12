module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasB.Cost.Classes

@[expose] public section

/-!
# A linear weight on one piece `(u, v]` (replaces [P] Lemma 6.4)

If `∑_{n ≤ N} a(n) = κN² + O(N log N)` (`Asym`), `u ≈ xK`, `v ≈ yK` (`|u − xK|, |v − yK| ≤ 1`, `0 ≤ x`, `y ≤ 2`), then
`∑_{u < n ≤ v} a(n)(αK + βn + γ) ≤ κK³(α(y² − x²) + (2/3)β(y³ − x³)) + M K²(1 + log K)`,
`M = 50(|α| + |β| + |γ|)(E + κ)`.  The main term is `2κK³ ∫_x^y (α + βt) t dt`.
-/

open Finset

namespace LucasB.Cost

theorem sum_Ioc_sub (a : ℕ → ℝ) {u v : ℕ} (h : u ≤ v) :
    ∑ n ∈ Ioc u v, a n = ∑ n ∈ Ioc 0 v, a n - ∑ n ∈ Ioc 0 u, a n := by
  rw [← Finset.sum_Ioc_consecutive a (Nat.zero_le u) h]; ring

theorem xlog_two_le {K v : ℕ} (hK : 1 ≤ K) (hv : v ≤ 2 * K) :
    (v : ℝ) * (1 + Real.log v) ≤ 4 * K * (1 + Real.log K) := by
  have h1 := xlog_mono hv
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 : Real.log ((2 * K : ℕ) : ℝ) = Real.log 2 + Real.log K := by
    push_cast; rw [Real.log_mul (by norm_num) hK'.ne']
  have h3 := Real.log_two_lt_d9
  have h4 := Real.log_natCast_nonneg K
  rw [h2] at h1
  push_cast at h1
  nlinarith

theorem pow_gap {a b M : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (ha1 : a ≤ b + 1) (hM : a ≤ M) :
    0 ≤ a ^ 2 - b ^ 2 ∧ a ^ 2 - b ^ 2 ≤ 2 * M ∧ 0 ≤ a ^ 3 - b ^ 3 ∧ a ^ 3 - b ^ 3 ≤ 3 * M ^ 2 := by
  have h0 : 0 ≤ a - b := by linarith
  have h1 : a - b ≤ 1 := by linarith
  have ha : 0 ≤ a := le_trans hb hab
  have e2 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  have e3 : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  have s2 : 0 ≤ a + b := by linarith
  have s3 : 0 ≤ a ^ 2 + a * b + b ^ 2 := by positivity
  have t2 : a + b ≤ 2 * M := by linarith
  have t3 : a ^ 2 + a * b + b ^ 2 ≤ 3 * M ^ 2 := by nlinarith
  refine ⟨by rw [e2]; positivity, ?_, by rw [e3]; positivity, ?_⟩
  · rw [e2]; calc (a - b) * (a + b) ≤ 1 * (2 * M) := mul_le_mul h1 t2 s2 zero_le_one
      _ = _ := by ring
  · rw [e3]; calc (a - b) * (a ^ 2 + a * b + b ^ 2) ≤ 1 * (3 * M ^ 2) := mul_le_mul h1 t3 s3 zero_le_one
      _ = _ := by ring

/-- The error constant of one piece. -/
noncomputable def pieceM (κ E α β γ : ℝ) : ℝ := 50 * (|α| + |β| + |γ|) * (E + κ)

set_option maxHeartbeats 1000000 in
theorem piece_le {a : ℕ → ℝ} {κ E : ℝ} (hA : Asym a κ E) (hκ : 0 ≤ κ) (hE : 0 ≤ E) {K : ℕ}
    (hK : 1 ≤ K) (α β γ : ℝ) {x y : ℝ} {u v : ℕ} (huv : u ≤ v) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2)
    (hu1 : (u : ℝ) ≤ x * K) (hu2 : x * K ≤ u + 1) (hv1 : (v : ℝ) ≤ y * K) (hv2 : y * K ≤ v + 1) :
    ∑ n ∈ Ioc u v, a n * (α * K + β * n + γ) ≤
      κ * (K : ℝ) ^ 3 * (α * (y ^ 2 - x ^ 2) + 2 / 3 * β * (y ^ 3 - x ^ 3)) +
        pieceM κ E α β γ * (K : ℝ) ^ 2 * (1 + Real.log K) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hlogK := Real.log_natCast_nonneg K
  set L : ℝ := (K : ℝ) ^ 2 * (1 + Real.log K) with hL
  have hKL : (K : ℝ) ^ 2 ≤ L := by nlinarith
  have hv2K : (v : ℝ) ≤ 2 * K := by nlinarith
  have hv2K' : v ≤ 2 * K := by exact_mod_cast hv2K
  have hu2K' : u ≤ 2 * K := huv.trans hv2K'
  have hu2K : (u : ℝ) ≤ 2 * K := by exact_mod_cast hu2K'
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
  set A : ℕ → ℝ := fun n => ∑ m ∈ Ioc 0 n, a m with hAdef
  set B : ℕ → ℝ := fun n => ∑ m ∈ Ioc 0 n, (m : ℝ) * a m with hBdef
  have hS : ∑ n ∈ Ioc u v, a n * (α * K + β * n + γ) =
      (α * K + γ) * (A v - A u) + β * (B v - B u) := by
    have e1 : ∑ n ∈ Ioc u v, a n * (α * K + β * n + γ) =
        (α * K + γ) * ∑ n ∈ Ioc u v, a n + β * ∑ n ∈ Ioc u v, (n : ℝ) * a n := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [e1, sum_Ioc_sub _ huv, sum_Ioc_sub _ huv]
  -- the error terms of `A` and `B`
  have hxl : ∀ w : ℕ, w ≤ 2 * K → (w : ℝ) * (1 + Real.log w) ≤ 4 * K * (1 + Real.log K) :=
    fun w hw => xlog_two_le hK hw
  have eA : ∀ w : ℕ, w ≤ 2 * K → |A w - κ * (w : ℝ) ^ 2| ≤ 4 * E * K * (1 + Real.log K) := by
    intro w hw
    calc _ ≤ E * w * (1 + Real.log w) := hA w
      _ = E * ((w : ℝ) * (1 + Real.log w)) := by ring
      _ ≤ E * (4 * K * (1 + Real.log K)) := mul_le_mul_of_nonneg_left (hxl w hw) hE
      _ = _ := by ring
  have eB : ∀ w : ℕ, w ≤ 2 * K →
      |B w - 2 * κ / 3 * (w : ℝ) ^ 3| ≤ 8 * (2 * E + κ) * L := by
    intro w hw
    have hw' : (w : ℝ) ≤ 2 * K := by exact_mod_cast hw
    have hw0 : (0 : ℝ) ≤ w := by positivity
    have hlw : 0 ≤ 1 + Real.log w := by linarith [Real.log_natCast_nonneg w]
    calc _ ≤ (2 * E + κ) * (w : ℝ) ^ 2 * (1 + Real.log w) := asym_mul_id hA hκ hE w
      _ = (2 * E + κ) * ((w : ℝ) * ((w : ℝ) * (1 + Real.log w))) := by ring
      _ ≤ (2 * E + κ) * ((2 * K) * (4 * K * (1 + Real.log K))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact mul_le_mul hw' (hxl w hw) (by positivity) (by linarith)
      _ = _ := by rw [hL]; ring
  -- the five terms
  set T1 := α * κ * K * (((v : ℝ) ^ 2 - (y * K) ^ 2) - ((u : ℝ) ^ 2 - (x * K) ^ 2))
  set T2 := γ * κ * ((v : ℝ) ^ 2 - (u : ℝ) ^ 2)
  set T3 := 2 / 3 * β * κ * (((v : ℝ) ^ 3 - (y * K) ^ 3) - ((u : ℝ) ^ 3 - (x * K) ^ 3))
  set T4 := (α * K + γ) * ((A v - κ * (v : ℝ) ^ 2) - (A u - κ * (u : ℝ) ^ 2))
  set T5 := β * ((B v - 2 * κ / 3 * (v : ℝ) ^ 3) - (B u - 2 * κ / 3 * (u : ℝ) ^ 3))
  have hsplit : (α * K + γ) * (A v - A u) + β * (B v - B u) =
      κ * (K : ℝ) ^ 3 * (α * (y ^ 2 - x ^ 2) + 2 / 3 * β * (y ^ 3 - x ^ 3)) +
        (T1 + T2 + T3 + T4 + T5) := by ring
  have hyK : y * K ≤ 2 * K := by nlinarith
  have hxK : x * K ≤ 2 * K := by nlinarith
  obtain ⟨gv1, gv2, gv3, gv4⟩ := pow_gap (by positivity : (0 : ℝ) ≤ v) hv1 hv2 hyK
  obtain ⟨gu1, gu2, gu3, gu4⟩ := pow_gap (by positivity : (0 : ℝ) ≤ u) hu1 hu2 hxK
  have hb1 : |((v : ℝ) ^ 2 - (y * K) ^ 2) - ((u : ℝ) ^ 2 - (x * K) ^ 2)| ≤ 4 * K := by
    have e : 2 * (2 * (K : ℝ)) = 4 * K := by ring
    rw [e] at gv2 gu2
    rw [abs_le]; constructor <;> linarith
  have hb3 : |((v : ℝ) ^ 3 - (y * K) ^ 3) - ((u : ℝ) ^ 3 - (x * K) ^ 3)| ≤ 12 * (K : ℝ) ^ 2 := by
    have e : 3 * (2 * (K : ℝ)) ^ 2 = 12 * (K : ℝ) ^ 2 := by ring
    rw [e] at gv4 gu4
    rw [abs_le]; constructor <;> linarith
  have h1 : |T1| ≤ 4 * |α| * κ * L := by
    calc |T1| = |α| * κ * K * |((v : ℝ) ^ 2 - (y * K) ^ 2) - ((u : ℝ) ^ 2 - (x * K) ^ 2)| := by
          simp only [T1, abs_mul, abs_of_nonneg hκ, abs_of_nonneg (by positivity : (0 : ℝ) ≤ K)]
      _ ≤ |α| * κ * K * (4 * K) := mul_le_mul_of_nonneg_left hb1 (by positivity)
      _ = 4 * |α| * κ * (K : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hKL (by positivity)
  have h2 : |T2| ≤ 4 * |γ| * κ * L := by
    have w1 : (u : ℝ) ^ 2 ≤ (v : ℝ) ^ 2 := pow_le_pow_left₀ hu0 huv' 2
    have w2 : (v : ℝ) ^ 2 ≤ (2 * K) ^ 2 := pow_le_pow_left₀ (by positivity) hv2K 2
    have w3 : (0 : ℝ) ≤ (u : ℝ) ^ 2 := by positivity
    have w4 : (2 * (K : ℝ)) ^ 2 = 4 * (K : ℝ) ^ 2 := by ring
    have w5 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
    have : |(v : ℝ) ^ 2 - (u : ℝ) ^ 2| ≤ 4 * (K : ℝ) ^ 2 := by
      rw [abs_le]; constructor <;> linarith
    calc |T2| = |γ| * κ * |(v : ℝ) ^ 2 - (u : ℝ) ^ 2| := by
          simp only [T2, abs_mul, abs_of_nonneg hκ]
      _ ≤ |γ| * κ * (4 * (K : ℝ) ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 4 * |γ| * κ * (K : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hKL (by positivity)
  have h3 : |T3| ≤ 8 * |β| * κ * L := by
    calc |T3| = 2 / 3 * |β| * κ * |((v : ℝ) ^ 3 - (y * K) ^ 3) - ((u : ℝ) ^ 3 - (x * K) ^ 3)| := by
          simp only [T3, abs_mul, abs_of_nonneg hκ]; norm_num
      _ ≤ 2 / 3 * |β| * κ * (12 * (K : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hb3 (by positivity)
      _ = 8 * |β| * κ * (K : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hKL (by positivity)
  have h4 : |T4| ≤ 8 * E * (|α| + |γ|) * L := by
    have hc : |α * K + γ| ≤ (|α| + |γ|) * K := by
      calc _ ≤ |α * K| + |γ| := abs_add_le _ _
        _ = |α| * K + |γ| := by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ K)]
        _ ≤ _ := by nlinarith [abs_nonneg γ]
    have he : |(A v - κ * (v : ℝ) ^ 2) - (A u - κ * (u : ℝ) ^ 2)| ≤ 8 * E * K * (1 + Real.log K) := by
      have := abs_sub_le' (A v - κ * (v : ℝ) ^ 2) (A u - κ * (u : ℝ) ^ 2)
      linarith [eA v hv2K', eA u hu2K']
    calc |T4| = |α * K + γ| * |(A v - κ * (v : ℝ) ^ 2) - (A u - κ * (u : ℝ) ^ 2)| := abs_mul _ _
      _ ≤ ((|α| + |γ|) * K) * (8 * E * K * (1 + Real.log K)) :=
          mul_le_mul hc he (abs_nonneg _) (by positivity)
      _ = _ := by rw [hL]; ring
  have h5 : |T5| ≤ 16 * |β| * (2 * E + κ) * L := by
    have he : |(B v - 2 * κ / 3 * (v : ℝ) ^ 3) - (B u - 2 * κ / 3 * (u : ℝ) ^ 3)| ≤
        16 * (2 * E + κ) * L := by
      have := abs_sub_le' (B v - 2 * κ / 3 * (v : ℝ) ^ 3) (B u - 2 * κ / 3 * (u : ℝ) ^ 3)
      linarith [eB v hv2K', eB u hu2K']
    calc |T5| = |β| * |(B v - 2 * κ / 3 * (v : ℝ) ^ 3) - (B u - 2 * κ / 3 * (u : ℝ) ^ 3)| := abs_mul _ _
      _ ≤ |β| * (16 * (2 * E + κ) * L) := mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ = _ := by ring
  have hT : T1 + T2 + T3 + T4 + T5 ≤ pieceM κ E α β γ * L := by
    have := le_abs_self (T1 + T2 + T3 + T4 + T5)
    have a1 := abs_add_le (T1 + T2 + T3 + T4) T5
    have a2 := abs_add_le (T1 + T2 + T3) T4
    have a3 := abs_add_le (T1 + T2) T3
    have a4 := abs_add_le T1 T2
    have hL0 : 0 ≤ L := by positivity
    have hα := abs_nonneg α
    have hβ := abs_nonneg β
    have hγ := abs_nonneg γ
    unfold pieceM
    linarith [mul_nonneg (mul_nonneg hα hκ) hL0, mul_nonneg (mul_nonneg hβ hκ) hL0,
      mul_nonneg (mul_nonneg hγ hκ) hL0, mul_nonneg (mul_nonneg hα hE) hL0,
      mul_nonneg (mul_nonneg hβ hE) hL0, mul_nonneg (mul_nonneg hγ hE) hL0]
  rw [hS, hsplit]
  rw [hL] at hT
  linarith

end LucasB.Cost
