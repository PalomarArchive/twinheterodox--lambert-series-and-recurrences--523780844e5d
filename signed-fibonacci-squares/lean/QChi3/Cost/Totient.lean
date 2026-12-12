module

public import Mathlib

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

-- Copied from telaviv/lucas-b-irrationality, LucasB/Cost/Totient.lean (same authors, same Mathlib v4.35.0).
-- Changes: namespace `QChi3.Cost`; the totient sum `Phi` is renamed `Tot` (clash with `QChi3.Phi`).

/-!
# The totient sum `Φ(N) = ∑_{n ≤ N} φ(n) = (3/π²) N² + O(N log N)` ([P] Lemma 6.3, first step)

* `totient_moebius`: `φ(n) = ∑_{ab = n} μ(a) b`;
* `Tot_eq`: `Φ(N) = ∑_{m ≤ N} μ(m) T(⌊N/m⌋)` with `T(k) = k(k+1)/2` (`ArithmeticFunction.sum_Ioc_mul_eq_sum_sum`);
* `tsum_moebius_div_sq`: `∑ μ(m)/m² = 6/π²` (from `LSeries_zeta_mul_Lseries_moebius` and `riemannZeta_two`);
* `Tot_asym`: `|Φ(N) − (3/π²) N²| ≤ 2 N (1 + log N)` (Hardy–Wright Theorem 330, with explicit constant).
-/

open Finset
open scoped ArithmeticFunction.Moebius

namespace QChi3.Cost

/-- `Φ(N) = ∑_{n ≤ N} φ(n)`. -/
noncomputable def Tot (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, (Nat.totient n : ℝ)

theorem totient_moebius (n : ℕ) (hn : 0 < n) :
    ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * (x.2 : ℝ) = Nat.totient n :=
  (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ) (f := fun n => (Nat.totient n : ℝ))
    (g := fun n => (n : ℝ))).mp (fun n _ => by exact_mod_cast Nat.sum_totient n) n hn

theorem sum_Ioc_id (k : ℕ) : ∑ j ∈ Ioc 0 k, (j : ℝ) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_Ioc_succ_top (by omega), ih]; push_cast; ring

theorem Tot_eq (N : ℕ) :
    Tot N = ∑ m ∈ Ioc 0 N, (μ m : ℝ) * (((N / m : ℕ) : ℝ) * ((N / m : ℕ) + 1) / 2) := by
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum (R := ℝ) (μ : ArithmeticFunction ℝ)
    ((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) N
  have h1 : Tot N = ∑ n ∈ Ioc 0 N, ((μ : ArithmeticFunction ℝ) *
      ((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)) n := by
    unfold Tot
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [ArithmeticFunction.mul_apply, ← totient_moebius n (mem_Ioc.mp hn).1]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [ArithmeticFunction.intCoe_apply, ArithmeticFunction.natCoe_apply]
  rw [h1, h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← sum_Ioc_id]
  simp [ArithmeticFunction.intCoe_apply, ArithmeticFunction.natCoe_apply]

/-! ### `∑ μ(m)/m² = 6/π²` -/

theorem summable_moebius_div_sq : Summable (fun m : ℕ => (μ m : ℝ) / (m : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ => 1 / (m : ℝ) ^ 2)
    (Real.summable_one_div_nat_pow.mpr (by norm_num)) fun m => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)]
  have : |(μ m : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  exact div_le_div_of_nonneg_right this (by positivity)

theorem tsum_moebius_div_sq : ∑' m : ℕ, (μ m : ℝ) / (m : ℝ) ^ 2 = 6 / Real.pi ^ 2 := by
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius (s := 2) (by norm_num)
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by norm_num), riemannZeta_two] at h
  have hL : LSeries (fun n => (μ n : ℂ)) 2 = ((∑' m : ℕ, (μ m : ℝ) / (m : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [LSeries.term_def]
    split_ifs with hn
    · simp [hn]
    · rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      push_cast
      rfl
  rw [hL] at h
  generalize ∑' m : ℕ, (μ m : ℝ) / (m : ℝ) ^ 2 = S at h ⊢
  have h' : ((Real.pi ^ 2 / 6 * S : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; exact h
  have h'' := Complex.ofReal_injective h'
  have hpi : Real.pi ^ 2 ≠ 0 := by positivity
  field_simp
  linarith

theorem tail_inv_sq_le (N : ℕ) : ∑' i : ℕ, 1 / ((i + (N + 1) : ℕ) : ℝ) ^ 2 ≤ 2 / ((N : ℝ) + 1) := by
  refine Real.tsum_le_of_sum_range_le (fun i => by positivity) fun M => ?_
  have h := sum_Ioo_inv_sq_le (α := ℝ) N (N + 1 + M)
  have e : ∑ i ∈ range M, 1 / ((i + (N + 1) : ℕ) : ℝ) ^ 2 =
      ∑ i ∈ Ioo N (N + 1 + M), ((i : ℝ) ^ 2)⁻¹ := by
    rw [← Finset.Ico_add_one_left_eq_Ioo, Finset.sum_Ico_eq_sum_range, show N + 1 + M - (N + 1) = M by omega]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_div]; congr 2; push_cast; ring
  rw [e]; exact h

theorem tail_moebius_le (N : ℕ) :
    |∑' m : ℕ, (μ m : ℝ) / (m : ℝ) ^ 2 - ∑ m ∈ Ioc 0 N, (μ m : ℝ) / (m : ℝ) ^ 2| ≤ 2 / ((N : ℝ) + 1) := by
  have hs := summable_moebius_div_sq
  have h : ∑ i ∈ range (N + 1), (μ i : ℝ) / (i : ℝ) ^ 2 +
      ∑' i : ℕ, (μ (i + (N + 1)) : ℝ) / ((i + (N + 1) : ℕ) : ℝ) ^ 2 =
      ∑' m : ℕ, (μ m : ℝ) / (m : ℝ) ^ 2 := hs.sum_add_tsum_nat_add (N + 1)
  have hr : ∑ i ∈ range (N + 1), (μ i : ℝ) / (i : ℝ) ^ 2 =
      ∑ m ∈ Ioc 0 N, (μ m : ℝ) / (m : ℝ) ^ 2 := by
    clear h
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_succ_top (by omega)]
  rw [← h, hr, add_sub_cancel_left]
  have hs' : Summable (fun i : ℕ => (μ (i + (N + 1)) : ℝ) / ((i + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun m : ℕ => (μ m : ℝ) / (m : ℝ) ^ 2) (N + 1)).mpr hs
  have hb : Summable (fun i : ℕ => 1 / ((i + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun m : ℕ => 1 / (m : ℝ) ^ 2) (N + 1)).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num))
  calc |∑' i : ℕ, (μ (i + (N + 1)) : ℝ) / ((i + (N + 1) : ℕ) : ℝ) ^ 2|
      ≤ ∑' i : ℕ, ‖(μ (i + (N + 1)) : ℝ) / ((i + (N + 1) : ℕ) : ℝ) ^ 2‖ :=
        norm_tsum_le_tsum_norm hs'.norm
    _ ≤ ∑' i : ℕ, 1 / ((i + (N + 1) : ℕ) : ℝ) ^ 2 := by
        refine hs'.norm.tsum_le_tsum (fun i => ?_) hb
        have hp : (0 : ℝ) ≤ ((i + (N + 1) : ℕ) : ℝ) ^ 2 := by positivity
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hp]
        have : |(μ (i + (N + 1)) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        exact div_le_div_of_nonneg_right this hp
    _ ≤ 2 / ((N : ℝ) + 1) := tail_inv_sq_le N

/-! ### The asymptotic -/

theorem floor_term_le (N m : ℕ) (hm : 0 < m) (hmN : m ≤ N) :
    |((N / m : ℕ) : ℝ) * ((N / m : ℕ) + 1) / 2 - ((N : ℝ) / m) ^ 2 / 2| ≤ (N : ℝ) / m := by
  set k : ℕ := N / m
  set x : ℝ := (N : ℝ) / m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk : (k : ℝ) ≤ x := Nat.cast_div_le
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hxk : x < k + 1 := by
    have h1 : N < m * (N / m + 1) := by
      have := Nat.mod_lt N hm; have := Nat.div_add_mod N m; nlinarith
    have h2 : (N : ℝ) < m * (k + 1) := by exact_mod_cast h1
    rw [div_lt_iff₀ hm']; linarith
  have hx1 : 1 ≤ x := by rw [le_div_iff₀ hm']; exact_mod_cast (by omega : 1 * m ≤ N)
  rw [abs_le]; constructor <;> nlinarith

theorem sum_inv_le_log (N : ℕ) : ∑ m ∈ Ioc 0 N, (1 : ℝ) / m ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc, show (1 : ℕ) = 0 + 1 from rfl, Finset.Icc_add_one_left_eq_Ioc] at h
  push_cast at h
  simpa [one_div] using h

theorem Tot_main (N : ℕ) :
    |Tot N - (N : ℝ) ^ 2 / 2 * ∑ m ∈ Ioc 0 N, (μ m : ℝ) / (m : ℝ) ^ 2| ≤
      N * (1 + Real.log N) := by
  rw [Tot_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ m ∈ Ioc 0 N, |(μ m : ℝ) * (((N / m : ℕ) : ℝ) * ((N / m : ℕ) + 1) / 2) -
        (N : ℝ) ^ 2 / 2 * ((μ m : ℝ) / (m : ℝ) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Ioc 0 N, (N : ℝ) * (1 / m) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' := mem_Ioc.mp hm
        have hmr : (0 : ℝ) < m := by exact_mod_cast hm'.1
        have e : (μ m : ℝ) * (((N / m : ℕ) : ℝ) * ((N / m : ℕ) + 1) / 2) -
            (N : ℝ) ^ 2 / 2 * ((μ m : ℝ) / (m : ℝ) ^ 2) = (μ m : ℝ) *
            (((N / m : ℕ) : ℝ) * ((N / m : ℕ) + 1) / 2 - ((N : ℝ) / m) ^ 2 / 2) := by
          field_simp
        rw [e, abs_mul]
        have h1 : |(μ m : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have h2 := floor_term_le N m hm'.1 hm'.2
        calc _ ≤ 1 * ((N : ℝ) / m) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = _ := by ring
    _ = N * ∑ m ∈ Ioc 0 N, (1 : ℝ) / m := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_le_log N) (by positivity)

/-- `|Φ(N) − (3/π²) N²| ≤ 2 N (1 + log N)`. -/
theorem Tot_asym (N : ℕ) : |Tot N - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2| ≤ 2 * N * (1 + Real.log N) := by
  have h1 := Tot_main N
  have h2 := tail_moebius_le N
  rw [tsum_moebius_div_sq] at h2
  have hN : (0 : ℝ) ≤ N := by positivity
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have h3 : |(N : ℝ) ^ 2 / 2 * ∑ m ∈ Ioc 0 N, (μ m : ℝ) / (m : ℝ) ^ 2 - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2|
      ≤ (N : ℝ) := by
    have e : (N : ℝ) ^ 2 / 2 * ∑ m ∈ Ioc 0 N, (μ m : ℝ) / (m : ℝ) ^ 2 - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2 =
        -((N : ℝ) ^ 2 / 2) * (6 / Real.pi ^ 2 - ∑ m ∈ Ioc 0 N, (μ m : ℝ) / (m : ℝ) ^ 2) := by ring
    rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    calc (N : ℝ) ^ 2 / 2 * |6 / Real.pi ^ 2 - ∑ m ∈ Ioc 0 N, (μ m : ℝ) / (m : ℝ) ^ 2|
        ≤ (N : ℝ) ^ 2 / 2 * (2 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (N : ℝ) := by
        rw [show (N : ℝ) ^ 2 / 2 * (2 / ((N : ℝ) + 1)) = N * (N / (N + 1)) by field_simp]
        have : (N : ℝ) / (N + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        nlinarith
  calc _ = |(Tot N - (N : ℝ) ^ 2 / 2 * ∑ m ∈ Ioc 0 N, (μ m : ℝ) / (m : ℝ) ^ 2) +
        ((N : ℝ) ^ 2 / 2 * ∑ m ∈ Ioc 0 N, (μ m : ℝ) / (m : ℝ) ^ 2 - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2)| := by
          ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ N * (1 + Real.log N) + (N : ℝ) := add_le_add h1 h3
    _ ≤ _ := by nlinarith

end QChi3.Cost
