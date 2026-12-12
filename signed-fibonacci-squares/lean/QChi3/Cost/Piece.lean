module

public import QChi3.Cost.Classes

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

-- Adapted from telaviv/lucas-b-irrationality, LucasB/Cost/Piece.lean (same authors, same Mathlib v4.35.0).
-- Changes: a general scale `N` (we use `N = M` for the cluster weights and `N = K` for the rank part) in place of
-- `K`, pieces up to `3N` instead of `2K`, and a correspondingly larger error constant `pieceM`.

/-!
# A linear weight on one piece `(u, v]` (replaces [P] Lemma 6.4 / the paper's Abel-summation lemma)

If `∑_{n ≤ N} a(n) = κN² + O(N log N)` (`Asym`), `u ≈ xN`, `v ≈ yN` (`|u − xN|, |v − yN| ≤ 1`, `0 ≤ x ≤ y ≤ 3`), then
`∑_{u < n ≤ v} a(n)(αN + βn + γ) ≤ κN³(α(y² − x²) + (2/3)β(y³ − x³)) + P N²(1 + log N)`,
`P = 100(|α| + |β| + |γ|)(E + κ)`.  The main term is `2κN³ ∫_x^y (α + βt) t dt`.
-/

open Finset

namespace QChi3.Cost

theorem sum_Ioc_sub (a : ℕ → ℝ) {u v : ℕ} (h : u ≤ v) :
    ∑ n ∈ Ioc u v, a n = ∑ n ∈ Ioc 0 v, a n - ∑ n ∈ Ioc 0 u, a n := by
  rw [← Finset.sum_Ioc_consecutive a (Nat.zero_le u) h]; ring

theorem xlog_three_le {N v : ℕ} (hN : 1 ≤ N) (hv : v ≤ 3 * N) :
    (v : ℝ) * (1 + Real.log v) ≤ 8 * N * (1 + Real.log N) := by
  have h1 := xlog_mono hv
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : Real.log ((3 * N : ℕ) : ℝ) = Real.log 3 + Real.log N := by
    push_cast; rw [Real.log_mul (by norm_num) hN'.ne']
  have h3 : Real.log 3 < 7 / 5 := by
    have := Real.log_two_lt_d9
    have h4 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
    have h5 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have h4 := Real.log_natCast_nonneg N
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
noncomputable def pieceM (κ E α β γ : ℝ) : ℝ := 100 * (|α| + |β| + |γ|) * (E + κ)

theorem pieceM_nonneg (κ E α β γ : ℝ) (hκ : 0 ≤ κ) (hE : 0 ≤ E) : 0 ≤ pieceM κ E α β γ := by
  unfold pieceM; positivity

set_option maxHeartbeats 1000000 in
theorem piece_le {a : ℕ → ℝ} {κ E : ℝ} (hA : Asym a κ E) (hκ : 0 ≤ κ) (hE : 0 ≤ E) {N : ℕ}
    (hN : 1 ≤ N) (α β γ : ℝ) {x y : ℝ} {u v : ℕ} (huv : u ≤ v) (_hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3)
    (hu1 : (u : ℝ) ≤ x * N) (hu2 : x * N ≤ u + 1) (hv1 : (v : ℝ) ≤ y * N) (hv2 : y * N ≤ v + 1) :
    ∑ n ∈ Ioc u v, a n * (α * N + β * n + γ) ≤
      κ * (N : ℝ) ^ 3 * (α * (y ^ 2 - x ^ 2) + 2 / 3 * β * (y ^ 3 - x ^ 3)) +
        pieceM κ E α β γ * (N : ℝ) ^ 2 * (1 + Real.log N) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN := Real.log_natCast_nonneg N
  set L : ℝ := (N : ℝ) ^ 2 * (1 + Real.log N) with hL
  have hNL : (N : ℝ) ^ 2 ≤ L := by nlinarith
  have hv3N : (v : ℝ) ≤ 3 * N := by nlinarith
  have hv3N' : v ≤ 3 * N := by exact_mod_cast hv3N
  have hu3N' : u ≤ 3 * N := huv.trans hv3N'
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
  set A : ℕ → ℝ := fun n => ∑ m ∈ Ioc 0 n, a m with hAdef
  set B : ℕ → ℝ := fun n => ∑ m ∈ Ioc 0 n, (m : ℝ) * a m with hBdef
  have hS : ∑ n ∈ Ioc u v, a n * (α * N + β * n + γ) =
      (α * N + γ) * (A v - A u) + β * (B v - B u) := by
    have e1 : ∑ n ∈ Ioc u v, a n * (α * N + β * n + γ) =
        (α * N + γ) * ∑ n ∈ Ioc u v, a n + β * ∑ n ∈ Ioc u v, (n : ℝ) * a n := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [e1, sum_Ioc_sub _ huv, sum_Ioc_sub _ huv]
  have hxl : ∀ w : ℕ, w ≤ 3 * N → (w : ℝ) * (1 + Real.log w) ≤ 8 * N * (1 + Real.log N) :=
    fun w hw => xlog_three_le hN hw
  have eA : ∀ w : ℕ, w ≤ 3 * N → |A w - κ * (w : ℝ) ^ 2| ≤ 8 * E * N * (1 + Real.log N) := by
    intro w hw
    calc _ ≤ E * w * (1 + Real.log w) := hA w
      _ = E * ((w : ℝ) * (1 + Real.log w)) := by ring
      _ ≤ E * (8 * N * (1 + Real.log N)) := mul_le_mul_of_nonneg_left (hxl w hw) hE
      _ = _ := by ring
  have eB : ∀ w : ℕ, w ≤ 3 * N →
      |B w - 2 * κ / 3 * (w : ℝ) ^ 3| ≤ 24 * (2 * E + κ) * L := by
    intro w hw
    have hw' : (w : ℝ) ≤ 3 * N := by exact_mod_cast hw
    have hw0 : (0 : ℝ) ≤ w := by positivity
    have hlw : 0 ≤ 1 + Real.log w := by linarith [Real.log_natCast_nonneg w]
    calc _ ≤ (2 * E + κ) * (w : ℝ) ^ 2 * (1 + Real.log w) := asym_mul_id hA hκ hE w
      _ = (2 * E + κ) * ((w : ℝ) * ((w : ℝ) * (1 + Real.log w))) := by ring
      _ ≤ (2 * E + κ) * ((3 * N) * (8 * N * (1 + Real.log N))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact mul_le_mul hw' (hxl w hw) (by positivity) (by linarith)
      _ = _ := by rw [hL]; ring
  set T1 := α * κ * N * (((v : ℝ) ^ 2 - (y * N) ^ 2) - ((u : ℝ) ^ 2 - (x * N) ^ 2))
  set T2 := γ * κ * ((v : ℝ) ^ 2 - (u : ℝ) ^ 2)
  set T3 := 2 / 3 * β * κ * (((v : ℝ) ^ 3 - (y * N) ^ 3) - ((u : ℝ) ^ 3 - (x * N) ^ 3))
  set T4 := (α * N + γ) * ((A v - κ * (v : ℝ) ^ 2) - (A u - κ * (u : ℝ) ^ 2))
  set T5 := β * ((B v - 2 * κ / 3 * (v : ℝ) ^ 3) - (B u - 2 * κ / 3 * (u : ℝ) ^ 3))
  have hsplit : (α * N + γ) * (A v - A u) + β * (B v - B u) =
      κ * (N : ℝ) ^ 3 * (α * (y ^ 2 - x ^ 2) + 2 / 3 * β * (y ^ 3 - x ^ 3)) +
        (T1 + T2 + T3 + T4 + T5) := by ring
  have hyN : y * N ≤ 3 * N := by nlinarith
  have hxN : x * N ≤ 3 * N := by nlinarith
  obtain ⟨gv1, gv2, gv3, gv4⟩ := pow_gap (by positivity : (0 : ℝ) ≤ v) hv1 hv2 hyN
  obtain ⟨gu1, gu2, gu3, gu4⟩ := pow_gap (by positivity : (0 : ℝ) ≤ u) hu1 hu2 hxN
  have hb1 : |((v : ℝ) ^ 2 - (y * N) ^ 2) - ((u : ℝ) ^ 2 - (x * N) ^ 2)| ≤ 6 * N := by
    have e : 2 * (3 * (N : ℝ)) = 6 * N := by ring
    rw [e] at gv2 gu2
    rw [abs_le]; constructor <;> linarith
  have hb3 : |((v : ℝ) ^ 3 - (y * N) ^ 3) - ((u : ℝ) ^ 3 - (x * N) ^ 3)| ≤ 27 * (N : ℝ) ^ 2 := by
    have e : 3 * (3 * (N : ℝ)) ^ 2 = 27 * (N : ℝ) ^ 2 := by ring
    rw [e] at gv4 gu4
    rw [abs_le]; constructor <;> linarith
  have h1 : |T1| ≤ 6 * |α| * κ * L := by
    calc |T1| = |α| * κ * N * |((v : ℝ) ^ 2 - (y * N) ^ 2) - ((u : ℝ) ^ 2 - (x * N) ^ 2)| := by
          simp only [T1, abs_mul, abs_of_nonneg hκ, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N)]
      _ ≤ |α| * κ * N * (6 * N) := mul_le_mul_of_nonneg_left hb1 (by positivity)
      _ = 6 * |α| * κ * (N : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hNL (by positivity)
  have h2 : |T2| ≤ 9 * |γ| * κ * L := by
    have w1 : (u : ℝ) ^ 2 ≤ (v : ℝ) ^ 2 := pow_le_pow_left₀ hu0 huv' 2
    have w2 : (v : ℝ) ^ 2 ≤ (3 * N) ^ 2 := pow_le_pow_left₀ (by positivity) hv3N 2
    have w3 : (0 : ℝ) ≤ (u : ℝ) ^ 2 := by positivity
    have w4 : (3 * (N : ℝ)) ^ 2 = 9 * (N : ℝ) ^ 2 := by ring
    have w5 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
    have : |(v : ℝ) ^ 2 - (u : ℝ) ^ 2| ≤ 9 * (N : ℝ) ^ 2 := by
      rw [abs_le]; constructor <;> linarith
    calc |T2| = |γ| * κ * |(v : ℝ) ^ 2 - (u : ℝ) ^ 2| := by
          simp only [T2, abs_mul, abs_of_nonneg hκ]
      _ ≤ |γ| * κ * (9 * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 9 * |γ| * κ * (N : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hNL (by positivity)
  have h3 : |T3| ≤ 18 * |β| * κ * L := by
    calc |T3| = 2 / 3 * |β| * κ * |((v : ℝ) ^ 3 - (y * N) ^ 3) - ((u : ℝ) ^ 3 - (x * N) ^ 3)| := by
          simp only [T3, abs_mul, abs_of_nonneg hκ]; norm_num
      _ ≤ 2 / 3 * |β| * κ * (27 * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hb3 (by positivity)
      _ = 18 * |β| * κ * (N : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hNL (by positivity)
  have h4 : |T4| ≤ 16 * E * (|α| + |γ|) * L := by
    have hc : |α * N + γ| ≤ (|α| + |γ|) * N := by
      calc _ ≤ |α * N| + |γ| := abs_add_le _ _
        _ = |α| * N + |γ| := by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N)]
        _ ≤ _ := by nlinarith [abs_nonneg γ]
    have he : |(A v - κ * (v : ℝ) ^ 2) - (A u - κ * (u : ℝ) ^ 2)| ≤ 16 * E * N * (1 + Real.log N) := by
      have := abs_sub_le' (A v - κ * (v : ℝ) ^ 2) (A u - κ * (u : ℝ) ^ 2)
      linarith [eA v hv3N', eA u hu3N']
    calc |T4| = |α * N + γ| * |(A v - κ * (v : ℝ) ^ 2) - (A u - κ * (u : ℝ) ^ 2)| := abs_mul _ _
      _ ≤ ((|α| + |γ|) * N) * (16 * E * N * (1 + Real.log N)) :=
          mul_le_mul hc he (abs_nonneg _) (by positivity)
      _ = _ := by rw [hL]; ring
  have h5 : |T5| ≤ 48 * |β| * (2 * E + κ) * L := by
    have he : |(B v - 2 * κ / 3 * (v : ℝ) ^ 3) - (B u - 2 * κ / 3 * (u : ℝ) ^ 3)| ≤
        48 * (2 * E + κ) * L := by
      have := abs_sub_le' (B v - 2 * κ / 3 * (v : ℝ) ^ 3) (B u - 2 * κ / 3 * (u : ℝ) ^ 3)
      linarith [eB v hv3N', eB u hu3N']
    calc |T5| = |β| * |(B v - 2 * κ / 3 * (v : ℝ) ^ 3) - (B u - 2 * κ / 3 * (u : ℝ) ^ 3)| := abs_mul _ _
      _ ≤ |β| * (48 * (2 * E + κ) * L) := mul_le_mul_of_nonneg_left he (abs_nonneg _)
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

end QChi3.Cost
