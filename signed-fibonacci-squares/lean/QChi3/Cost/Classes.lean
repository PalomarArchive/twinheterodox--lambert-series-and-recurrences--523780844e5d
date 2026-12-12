module

public import QChi3.Cost.Totient

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

-- Adapted from telaviv/lucas-b-irrationality, LucasB/Cost/Classes.lean (same authors, same Mathlib v4.35.0).
-- Changes: the residue classes mod 2 (`φ(2n)`, odd `n`) are replaced by the classes mod 3 (`φ(3n)`, `3 ∤ n`),
-- with the recursion `Ψ(N) = 2 Tot(N) + Ψ(N/3)`; error constant `7`.

/-!
# Totient sums over `3 ∤ n` and over `3n` ([P] §6.1, "Densities")

* `Asym a κ E`: `|∑_{n ≤ N} a(n) − κ N²| ≤ E N (1 + log N)` for every `N`;
* `Psum_rec`: `Ψ(N) = ∑_{m ≤ N} φ(3m) = 2 Tot(N) + Ψ(N/3)`; `Tot_split`: `Tot(N) = ∑_{n ≤ N, 3 ∤ n} φ(n) + Ψ(N/3)`;
* `asym_three`: `Asym (φ(3·)) (27/(4π²)) 7`; `asym_A`: `Asym (φ · [3 ∤ ·]) (9/(4π²)) 7`;
* `asym_mul_id`: the first moment, `|∑_{n ≤ N} n a(n) − (2κ/3) N³| ≤ (2E + κ) N² (1 + log N)`.
-/

open Finset

namespace QChi3.Cost

theorem abs_sub_le' (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have := abs_add_le a (-b); rwa [abs_neg, ← sub_eq_add_neg] at this

/-- The asymptotic `∑_{n ≤ N} a(n) = κ N² + O(N log N)` with explicit constant `E`. -/
def Asym (a : ℕ → ℝ) (κ E : ℝ) : Prop :=
  ∀ N : ℕ, |∑ n ∈ Ioc 0 N, a n - κ * (N : ℝ) ^ 2| ≤ E * N * (1 + Real.log N)

/-- `Ψ(N) = ∑_{m ≤ N} φ(3m)`. -/
noncomputable def Psum (N : ℕ) : ℝ := ∑ m ∈ Ioc 0 N, (Nat.totient (3 * m) : ℝ)

/-- The totient restricted to `3 ∤ n`. -/
noncomputable def aA (n : ℕ) : ℝ := if n % 3 ≠ 0 then (Nat.totient n : ℝ) else 0

/-- `∑_{n ≤ N, 3 ∤ n} φ(n)`. -/
noncomputable def Asum (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, aA n

theorem totient_three_mul (m : ℕ) :
    (Nat.totient (3 * m) : ℝ) = 2 * Nat.totient m + if m % 3 = 0 then (Nat.totient m : ℝ) else 0 := by
  split_ifs with h
  · rw [Nat.totient_mul_of_dvd (show 3 ∣ m from Nat.dvd_of_mod_eq_zero h)]; push_cast; ring
  · have hc : Nat.Coprime 3 m := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
    rw [Nat.totient_mul hc, Nat.totient_prime Nat.prime_three]; push_cast; ring

theorem Psum_rec (N : ℕ) : Psum N = 2 * Tot N + Psum (N / 3) := by
  induction N with
  | zero => simp [Psum, Tot]
  | succ N ih =>
    unfold Psum Tot at *
    rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega), ih,
      totient_three_mul]
    by_cases h : (N + 1) % 3 = 0
    · rw [show (N + 1) / 3 = N / 3 + 1 by omega, Finset.sum_Ioc_succ_top (by omega), if_pos h,
        show 3 * (N / 3 + 1) = N + 1 by omega]
      ring
    · rw [show (N + 1) / 3 = N / 3 by omega, if_neg h]; ring

theorem Tot_split (N : ℕ) : Tot N = Asum N + Psum (N / 3) := by
  induction N with
  | zero => simp [Psum, Tot, Asum]
  | succ N ih =>
    unfold Psum Tot Asum at *
    rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega), ih]
    unfold aA
    by_cases h : (N + 1) % 3 = 0
    · rw [show (N + 1) / 3 = N / 3 + 1 by omega, Finset.sum_Ioc_succ_top (by omega), if_neg (by omega),
        show 3 * (N / 3 + 1) = N + 1 by omega]
      ring
    · rw [show (N + 1) / 3 = N / 3 by omega, if_pos h]; ring

theorem pi_sq_gt : (9.8696 : ℝ) < Real.pi ^ 2 := by
  have h := Real.pi_gt_d6
  nlinarith

theorem third_bound (N : ℕ) :
    ((N / 3 : ℕ) : ℝ) * (1 + Real.log (N / 3 : ℕ)) ≤ (N : ℝ) / 3 * (1 + Real.log N) := by
  have h1 : ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : N / 3 * 3 ≤ N)
  have h2 : Real.log (N / 3 : ℕ) ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos (N / 3) with h | h
    · rw [h]; simp [Real.log_natCast_nonneg]
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.div_le_self N 3)
  have h3 : 0 ≤ 1 + Real.log (N / 3 : ℕ) := by linarith [Real.log_natCast_nonneg (N / 3)]
  calc _ ≤ (N : ℝ) / 3 * (1 + Real.log (N / 3 : ℕ)) := mul_le_mul_of_nonneg_right h1 h3
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem third_sq (N : ℕ) : |((N / 3 : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 / 9| ≤ (N : ℝ) / 2 := by
  have h1 : ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : N / 3 * 3 ≤ N)
  have h2 : (N : ℝ) / 3 ≤ ((N / 3 : ℕ) : ℝ) + 2 / 3 := by
    have : (N : ℝ) ≤ 3 * ((N / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega : N ≤ 3 * (N / 3) + 2)
    linarith
  have h0 : (0 : ℝ) ≤ ((N / 3 : ℕ) : ℝ) := by positivity
  rw [abs_le]; constructor <;> nlinarith

/-- The density of `φ(3m)`. -/
noncomputable def kB : ℝ := 27 / (4 * Real.pi ^ 2)

/-- The density of `φ(n)[3 ∤ n]`. -/
noncomputable def kA : ℝ := 9 / (4 * Real.pi ^ 2)

theorem kB_nonneg : 0 ≤ kB := by unfold kB; positivity

theorem kA_nonneg : 0 ≤ kA := by unfold kA; positivity

theorem kB_le : kB ≤ 7 / 10 := by
  have := pi_sq_gt
  unfold kB; rw [div_le_iff₀ (by positivity)]; linarith

theorem Psum_asym (N : ℕ) : |Psum N - kB * (N : ℝ) ^ 2| ≤ 7 * N * (1 + Real.log N) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp [Psum]
    have hh := ih (N / 3) (by omega)
    have hP := Tot_asym N
    have hb := third_bound N
    have hs := third_sq N
    have hk := kB_le
    have hk0 := kB_nonneg
    have hlog := Real.log_natCast_nonneg N
    have hN : (0 : ℝ) ≤ N := by positivity
    rw [Psum_rec]
    have e : 2 * Tot N + Psum (N / 3) - kB * (N : ℝ) ^ 2 =
        2 * (Tot N - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2) +
        (Psum (N / 3) - kB * ((N / 3 : ℕ) : ℝ) ^ 2) +
        kB * (((N / 3 : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 / 9) := by
      unfold kB; field_simp; ring
    rw [e]
    have h3 : |kB * (((N / 3 : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 / 9)| ≤ (N : ℝ) / 2 := by
      rw [abs_mul, abs_of_nonneg hk0]
      calc _ ≤ 1 * ((N : ℝ) / 2) := mul_le_mul (by linarith) hs (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    have h2 : |2 * (Tot N - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2)| ≤ 4 * N * (1 + Real.log N) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    calc _ ≤ |2 * (Tot N - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2)| +
          |Psum (N / 3) - kB * ((N / 3 : ℕ) : ℝ) ^ 2| +
          |kB * (((N / 3 : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 / 9)| := abs_add_three _ _ _
      _ ≤ 4 * N * (1 + Real.log N) + 7 * (((N / 3 : ℕ) : ℝ) * (1 + Real.log (N / 3 : ℕ))) +
          (N : ℝ) / 2 := by
          have : 7 * ((N / 3 : ℕ) : ℝ) * (1 + Real.log (N / 3 : ℕ)) =
            7 * (((N / 3 : ℕ) : ℝ) * (1 + Real.log (N / 3 : ℕ))) := by ring
          linarith
      _ ≤ _ := by nlinarith

theorem Asum_asym (N : ℕ) : |Asum N - kA * (N : ℝ) ^ 2| ≤ 7 * N * (1 + Real.log N) := by
  have hE := Psum_asym (N / 3)
  have hP := Tot_asym N
  have hb := third_bound N
  have hs := third_sq N
  have hk := kB_le
  have hk0 := kB_nonneg
  have hlog := Real.log_natCast_nonneg N
  have hN : (0 : ℝ) ≤ N := by positivity
  have hO : Asum N = Tot N - Psum (N / 3) := by rw [Tot_split]; ring
  rw [hO]
  have e : Tot N - Psum (N / 3) - kA * (N : ℝ) ^ 2 =
      (Tot N - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2) -
      (Psum (N / 3) - kB * ((N / 3 : ℕ) : ℝ) ^ 2) -
      kB * (((N / 3 : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 / 9) := by
    unfold kA kB; field_simp; ring
  rw [e]
  have h3 : |kB * (((N / 3 : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 / 9)| ≤ (N : ℝ) / 2 := by
    rw [abs_mul, abs_of_nonneg hk0]
    calc _ ≤ 1 * ((N : ℝ) / 2) := mul_le_mul (by linarith) hs (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  calc _ ≤ |Tot N - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2| +
        |Psum (N / 3) - kB * ((N / 3 : ℕ) : ℝ) ^ 2| +
        |kB * (((N / 3 : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 / 9)| := by
        have i1 := abs_sub_le' (Tot N - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2 -
          (Psum (N / 3) - kB * ((N / 3 : ℕ) : ℝ) ^ 2))
          (kB * (((N / 3 : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2 / 9))
        have i2 := abs_sub_le' (Tot N - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2)
          (Psum (N / 3) - kB * ((N / 3 : ℕ) : ℝ) ^ 2)
        linarith
    _ ≤ 2 * N * (1 + Real.log N) + 7 * (((N / 3 : ℕ) : ℝ) * (1 + Real.log (N / 3 : ℕ))) +
        (N : ℝ) / 2 := by
        have : 7 * ((N / 3 : ℕ) : ℝ) * (1 + Real.log (N / 3 : ℕ)) =
          7 * (((N / 3 : ℕ) : ℝ) * (1 + Real.log (N / 3 : ℕ))) := by ring
        linarith
    _ ≤ _ := by nlinarith

theorem asym_three : Asym (fun m => (Nat.totient (3 * m) : ℝ)) kB 7 := Psum_asym

theorem asym_A : Asym aA kA 7 := Asum_asym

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

end QChi3.Cost
