module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasB.Cost.Totient

@[expose] public section

/-!
# Totient sums over odd `n` and over `2n` ([P] Lemma 6.3), and the linear-weight lemma

* `Asym a κ E`: `|∑_{n ≤ N} a(n) − κ N²| ≤ E N (1 + log N)` for every `N`;
* `Esum_rec`: `∑_{m ≤ N} φ(2m) = Φ(N) + ∑_{m ≤ N/2} φ(2m)`; `Phi_split`: `Φ(N) = ∑_{n ≤ N odd} φ(n) + ∑_{m ≤ N/2} φ(2m)`;
* `asym_even`: `Asym (φ(2·)) (4/π²) 5`; `asym_odd`: `Asym (φ · [odd]) (2/π²) 5`;
* `asym_mul_id`: the first moment, `|∑_{n ≤ N} n a(n) − (2κ/3) N³| ≤ (2E + κ) N² (1 + log N)`;
* `piece_le`: for a linear weight `αK + βn + γ` on `(u, v]` with `u ≈ xK`, `v ≈ yK`,
  `∑ a(n)(αK + βn + γ) ≤ κ K³ (α(y² − x²) + (2/3)β(y³ − x³)) + M K² (1 + log K)`.
  This replaces [P] Lemma 6.4 (partial summation): on each piece the weight is linear.
-/

open Finset

namespace LucasB.Cost

theorem abs_sub_le' (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have := abs_add_le a (-b); rwa [abs_neg, ← sub_eq_add_neg] at this

/-- The asymptotic `∑_{n ≤ N} a(n) = κ N² + O(N log N)` with explicit constant `E`. -/
def Asym (a : ℕ → ℝ) (κ E : ℝ) : Prop :=
  ∀ N : ℕ, |∑ n ∈ Ioc 0 N, a n - κ * (N : ℝ) ^ 2| ≤ E * N * (1 + Real.log N)

/-- `∑_{m ≤ N} φ(2m)`. -/
noncomputable def Esum (N : ℕ) : ℝ := ∑ m ∈ Ioc 0 N, (Nat.totient (2 * m) : ℝ)

/-- The odd-restricted totient. -/
noncomputable def aOdd (n : ℕ) : ℝ := if n % 2 = 1 then (Nat.totient n : ℝ) else 0

/-- `∑_{n ≤ N, n odd} φ(n)`. -/
noncomputable def Osum (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, aOdd n

theorem totient_two_mul (m : ℕ) :
    (Nat.totient (2 * m) : ℝ) = Nat.totient m + if m % 2 = 0 then (Nat.totient m : ℝ) else 0 := by
  split_ifs with h
  · rw [Nat.totient_mul_of_prime_of_dvd (Nat.dvd_of_mod_eq_zero h)]; push_cast; ring
  · have hc : Nat.Coprime 2 m := by
      rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr (by omega)
    rw [Nat.totient_mul hc]; simp

theorem Esum_rec (N : ℕ) : Esum N = Phi N + Esum (N / 2) := by
  induction N with
  | zero => simp [Esum, Phi]
  | succ N ih =>
    unfold Esum Phi at *
    rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega), ih,
      totient_two_mul]
    rcases Nat.mod_two_eq_zero_or_one N with h | h
    · rw [show (N + 1) / 2 = N / 2 by omega, if_neg (by omega)]; ring
    · rw [show (N + 1) / 2 = N / 2 + 1 by omega, Finset.sum_Ioc_succ_top (by omega), if_pos (by omega),
        show 2 * (N / 2 + 1) = N + 1 by omega]
      ring

theorem Phi_split (N : ℕ) : Phi N = Osum N + Esum (N / 2) := by
  induction N with
  | zero => simp [Esum, Phi, Osum]
  | succ N ih =>
    unfold Esum Phi Osum at *
    rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega), ih]
    unfold aOdd
    rcases Nat.mod_two_eq_zero_or_one N with h | h
    · rw [show (N + 1) / 2 = N / 2 by omega, if_pos (by omega)]; ring
    · rw [show (N + 1) / 2 = N / 2 + 1 by omega, Finset.sum_Ioc_succ_top (by omega), if_neg (by omega),
        show 2 * (N / 2 + 1) = N + 1 by omega]
      ring

theorem pi_sq_gt : (9.8696 : ℝ) < Real.pi ^ 2 := by
  have h := Real.pi_gt_d6
  nlinarith

theorem half_bound (N : ℕ) :
    ((N / 2 : ℕ) : ℝ) * (1 + Real.log (N / 2 : ℕ)) ≤ (N : ℝ) / 2 * (1 + Real.log N) := by
  have h1 : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : N / 2 * 2 ≤ N)
  have h2 : Real.log (N / 2 : ℕ) ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos (N / 2) with h | h
    · rw [h]; simp [Real.log_natCast_nonneg]
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.div_le_self N 2)
  have h3 : 0 ≤ 1 + Real.log (N / 2 : ℕ) := by linarith [Real.log_natCast_nonneg (N / 2)]
  calc _ ≤ (N : ℝ) / 2 * (1 + Real.log (N / 2 : ℕ)) := mul_le_mul_of_nonneg_right h1 h3
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem half_sq (N : ℕ) : |((N / 2 : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 / 4| ≤ (N : ℝ) / 2 := by
  have h1 : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : N / 2 * 2 ≤ N)
  have h2 : (N : ℝ) / 2 ≤ ((N / 2 : ℕ) : ℝ) + 1 / 2 := by
    have : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ 2 * (N / 2) + 1)
    linarith
  have h0 : (0 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by positivity
  rw [abs_le]; constructor <;> nlinarith

theorem Esum_asym (N : ℕ) : |Esum N - 4 / Real.pi ^ 2 * (N : ℝ) ^ 2| ≤ 5 * N * (1 + Real.log N) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp [Esum]
    have hh := ih (N / 2) (by omega)
    have hP := Phi_asym N
    have hb := half_bound N
    have hs := half_sq N
    have hpi := pi_sq_gt
    have hk : 4 / Real.pi ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hk0 : 0 ≤ 4 / Real.pi ^ 2 := by positivity
    have hlog := Real.log_natCast_nonneg N
    have hN : (0 : ℝ) ≤ N := by positivity
    rw [Esum_rec]
    have e : Phi N + Esum (N / 2) - 4 / Real.pi ^ 2 * (N : ℝ) ^ 2 =
        (Phi N - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2) +
        (Esum (N / 2) - 4 / Real.pi ^ 2 * ((N / 2 : ℕ) : ℝ) ^ 2) +
        4 / Real.pi ^ 2 * (((N / 2 : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 / 4) := by
      field_simp; ring
    rw [e]
    have h3 : |4 / Real.pi ^ 2 * (((N / 2 : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 / 4)| ≤ (N : ℝ) / 4 := by
      rw [abs_mul, abs_of_nonneg hk0]
      calc _ ≤ 1 / 2 * ((N : ℝ) / 2) := mul_le_mul hk hs (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    calc _ ≤ |Phi N - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2| +
          |Esum (N / 2) - 4 / Real.pi ^ 2 * ((N / 2 : ℕ) : ℝ) ^ 2| +
          |4 / Real.pi ^ 2 * (((N / 2 : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 / 4)| := abs_add_three _ _ _
      _ ≤ 2 * N * (1 + Real.log N) + 5 * (((N / 2 : ℕ) : ℝ) * (1 + Real.log (N / 2 : ℕ))) + (N : ℝ) / 4 := by
          have : 5 * ((N / 2 : ℕ) : ℝ) * (1 + Real.log (N / 2 : ℕ)) =
            5 * (((N / 2 : ℕ) : ℝ) * (1 + Real.log (N / 2 : ℕ))) := by ring
          linarith
      _ ≤ _ := by nlinarith

theorem Osum_asym (N : ℕ) : |Osum N - 2 / Real.pi ^ 2 * (N : ℝ) ^ 2| ≤ 5 * N * (1 + Real.log N) := by
  have hE := Esum_asym (N / 2)
  have hP := Phi_asym N
  have hb := half_bound N
  have hs := half_sq N
  have hpi := pi_sq_gt
  have hk : 4 / Real.pi ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hk0 : 0 ≤ 4 / Real.pi ^ 2 := by positivity
  have hlog := Real.log_natCast_nonneg N
  have hN : (0 : ℝ) ≤ N := by positivity
  have hO : Osum N = Phi N - Esum (N / 2) := by rw [Phi_split]; ring
  rw [hO]
  have e : Phi N - Esum (N / 2) - 2 / Real.pi ^ 2 * (N : ℝ) ^ 2 =
      (Phi N - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2) -
      (Esum (N / 2) - 4 / Real.pi ^ 2 * ((N / 2 : ℕ) : ℝ) ^ 2) -
      4 / Real.pi ^ 2 * (((N / 2 : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 / 4) := by
    field_simp; ring
  rw [e]
  have h3 : |4 / Real.pi ^ 2 * (((N / 2 : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 / 4)| ≤ (N : ℝ) / 4 := by
    rw [abs_mul, abs_of_nonneg hk0]
    calc _ ≤ 1 / 2 * ((N : ℝ) / 2) := mul_le_mul hk hs (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  calc _ ≤ |Phi N - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2| +
        |Esum (N / 2) - 4 / Real.pi ^ 2 * ((N / 2 : ℕ) : ℝ) ^ 2| +
        |4 / Real.pi ^ 2 * (((N / 2 : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 / 4)| := by
        have i1 := abs_sub_le' (Phi N - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2 -
          (Esum (N / 2) - 4 / Real.pi ^ 2 * ((N / 2 : ℕ) : ℝ) ^ 2))
          (4 / Real.pi ^ 2 * (((N / 2 : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 / 4))
        have i2 := abs_sub_le' (Phi N - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2)
          (Esum (N / 2) - 4 / Real.pi ^ 2 * ((N / 2 : ℕ) : ℝ) ^ 2)
        linarith
    _ ≤ 2 * N * (1 + Real.log N) + 5 * (((N / 2 : ℕ) : ℝ) * (1 + Real.log (N / 2 : ℕ))) + (N : ℝ) / 4 := by
        have : 5 * ((N / 2 : ℕ) : ℝ) * (1 + Real.log (N / 2 : ℕ)) =
          5 * (((N / 2 : ℕ) : ℝ) * (1 + Real.log (N / 2 : ℕ))) := by ring
        linarith
    _ ≤ _ := by nlinarith

theorem asym_even : Asym (fun m => (Nat.totient (2 * m) : ℝ)) (4 / Real.pi ^ 2) 5 := Esum_asym

theorem asym_odd : Asym aOdd (2 / Real.pi ^ 2) 5 := Osum_asym

/-! ### The first moment -/

theorem sum_range_sq (N : ℕ) : ∑ m ∈ range N, (m : ℝ) ^ 2 = N * (N - 1) * (2 * N - 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem moment_eq (a : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (n : ℝ) * a n =
      N * ∑ n ∈ Ioc 0 N, a n - ∑ m ∈ range N, ∑ n ∈ Ioc 0 m, a n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih, Finset.sum_range_succ, Finset.sum_Ioc_succ_top (by omega)]
    push_cast; ring

theorem xlog_mono {m N : ℕ} (h : m ≤ N) :
    (m : ℝ) * (1 + Real.log m) ≤ N * (1 + Real.log N) := by
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp; have := Real.log_natCast_nonneg N; positivity
  have h1 : (m : ℝ) ≤ N := by exact_mod_cast h
  have h2 : Real.log m ≤ Real.log N := Real.log_le_log (by exact_mod_cast hm) h1
  have h3 := Real.log_natCast_nonneg m
  nlinarith

theorem asym_mul_id {a : ℕ → ℝ} {κ E : ℝ} (hA : Asym a κ E) (hκ : 0 ≤ κ) (hE : 0 ≤ E) (N : ℕ) :
    |∑ n ∈ Ioc 0 N, (n : ℝ) * a n - 2 * κ / 3 * (N : ℝ) ^ 3| ≤
      (2 * E + κ) * (N : ℝ) ^ 2 * (1 + Real.log N) := by
  rw [moment_eq]
  have hN : (0 : ℝ) ≤ N := by positivity
  have hlog := Real.log_natCast_nonneg N
  have hsq := sum_range_sq N
  have e : (N : ℝ) * ∑ n ∈ Ioc 0 N, a n - ∑ m ∈ range N, ∑ n ∈ Ioc 0 m, a n - 2 * κ / 3 * (N : ℝ) ^ 3 =
      N * (∑ n ∈ Ioc 0 N, a n - κ * (N : ℝ) ^ 2) -
        ∑ m ∈ range N, (∑ n ∈ Ioc 0 m, a n - κ * (m : ℝ) ^ 2) +
        κ * ((N : ℝ) ^ 3 / 3 - ∑ m ∈ range N, (m : ℝ) ^ 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [e]
  have h1 : |(N : ℝ) * (∑ n ∈ Ioc 0 N, a n - κ * (N : ℝ) ^ 2)| ≤ E * (N : ℝ) ^ 2 * (1 + Real.log N) := by
    rw [abs_mul, abs_of_nonneg hN]
    calc _ ≤ (N : ℝ) * (E * N * (1 + Real.log N)) := mul_le_mul_of_nonneg_left (hA N) hN
      _ = _ := by ring
  have h2 : |∑ m ∈ range N, (∑ n ∈ Ioc 0 m, a n - κ * (m : ℝ) ^ 2)| ≤
      E * (N : ℝ) ^ 2 * (1 + Real.log N) := by
    calc _ ≤ ∑ m ∈ range N, |∑ n ∈ Ioc 0 m, a n - κ * (m : ℝ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ range N, E * ((N : ℝ) * (1 + Real.log N)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          calc _ ≤ E * m * (1 + Real.log m) := hA m
            _ = E * ((m : ℝ) * (1 + Real.log m)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (xlog_mono (mem_range.mp hm).le) hE
      _ = _ := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring
  have h3 : |κ * ((N : ℝ) ^ 3 / 3 - ∑ m ∈ range N, (m : ℝ) ^ 2)| ≤ κ * (N : ℝ) ^ 2 * (1 + Real.log N) := by
    rw [hsq, abs_mul, abs_of_nonneg hκ]
    have e2 : (N : ℝ) ^ 3 / 3 - N * (N - 1) * (2 * N - 1) / 6 = (N : ℝ) ^ 2 / 2 - N / 6 := by ring
    rw [e2]
    have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by norm_num) N
    have : |(N : ℝ) ^ 2 / 2 - N / 6| ≤ (N : ℝ) ^ 2 * (1 + Real.log N) := by
      rw [abs_le]; constructor <;> nlinarith [mul_nonneg (sq_nonneg (N : ℝ)) hlog]
    calc _ ≤ κ * ((N : ℝ) ^ 2 * (1 + Real.log N)) := mul_le_mul_of_nonneg_left this hκ
      _ = _ := by ring
  calc _ ≤ |(N : ℝ) * (∑ n ∈ Ioc 0 N, a n - κ * (N : ℝ) ^ 2)| +
        |∑ m ∈ range N, (∑ n ∈ Ioc 0 m, a n - κ * (m : ℝ) ^ 2)| +
        |κ * ((N : ℝ) ^ 3 / 3 - ∑ m ∈ range N, (m : ℝ) ^ 2)| := by
        have i1 := abs_add_le ((N : ℝ) * (∑ n ∈ Ioc 0 N, a n - κ * (N : ℝ) ^ 2) -
          ∑ m ∈ range N, (∑ n ∈ Ioc 0 m, a n - κ * (m : ℝ) ^ 2))
          (κ * ((N : ℝ) ^ 3 / 3 - ∑ m ∈ range N, (m : ℝ) ^ 2))
        have i2 := abs_sub_le' ((N : ℝ) * (∑ n ∈ Ioc 0 N, a n - κ * (N : ℝ) ^ 2))
          (∑ m ∈ range N, (∑ n ∈ Ioc 0 m, a n - κ * (m : ℝ) ^ 2))
        linarith
    _ ≤ _ := by linarith

end LucasB.Cost
