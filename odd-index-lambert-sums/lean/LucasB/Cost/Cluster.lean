module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasB.Defs
public import LucasInd.Cost.Cluster

@[expose] public section

/-!
# Cluster costs per segment ([P] Lemmas 6.1 and 6.2)

For `1 ≤ e ≤ K`, `q = ⌊K/e⌋`, `s = K mod e`:
* `clusterSize_eq`: `m_r = q + 1` for `r ≤ s` and `m_r = q` for `s < r ≤ e`;
* `Wsum_eq`, `Bsum_eq`: `W = s c(q+1) + (e−1−s) c(q) + c′(q)`, and the same for `B` with `c̃`;
  `Bsum_real`: `B = K(c̃(q+1) − c̃(q)) + e((q+1)c̃(q) − q c̃(q+1)) + (c̃′(q) − c̃(q))` (the chord, Lemma 6.1);
* `cT_succ_succ`, `cT_bound`: `c̃(m+2) = c̃(m) + m + 5` (`m ≥ 3`) and `4c̃(m) ≤ (m+3)² + 2m` (Lemma 6.2(i));
* `Wsum_small`: `W + 4e ≤ 4K + 3` when `K < 4e` (Lemma 6.2(iii): `g = 4 − 4x` on `[1/4, 1]`);
* `four_mul_Bsum_le`: `4 e B ≤ K² + 10Ke + 18e² + 8e` (the tail bound `g̃(x)x ≤ 1/4 + O(x)`).
-/

open Finset

namespace LucasB.Cost

open LucasInd

/-! ### Cluster sizes -/

theorem clusterSize_eq_aux {K e r : ℕ} (hr : 1 ≤ r) (hre : r ≤ e) (hrK : r ≤ K) :
    clusterSize K e r = (K - r) / e + 1 := by
  have he : 0 < e := by omega
  unfold clusterSize
  have hset : (Icc 1 K).filter (fun a => a % e = r % e) =
      (range ((K - r) / e + 1)).image (fun j => r + e * j) := by
    ext a
    simp only [mem_filter, mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨⟨ha1, haK⟩, hmod⟩
      have hra : r ≤ a := by
        rcases Nat.lt_or_ge r e with h | h
        · rw [Nat.mod_eq_of_lt h] at hmod; have := Nat.mod_le a e; omega
        · have hre' : r = e := le_antisymm hre h
          subst hre'
          rw [Nat.mod_self] at hmod
          exact Nat.le_of_dvd ha1 (Nat.dvd_of_mod_eq_zero hmod)
      have hdvd : e ∣ a - r := (Nat.modEq_iff_dvd' hra).mp hmod.symm
      obtain ⟨j, hj⟩ := hdvd
      refine ⟨j, ?_, by omega⟩
      have : j ≤ (K - r) / e := by
        rw [Nat.le_div_iff_mul_le he, mul_comm]; omega
      omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have h1 := Nat.mul_div_le (K - r) e
        have h2 : e * j ≤ e * ((K - r) / e) := Nat.mul_le_mul_left e (by omega)
        omega
      · simp [Nat.add_mul_mod_self_left]
  rw [hset, card_image_of_injective _ (fun i j h => by simpa [he.ne'] using h), card_range]

theorem clusterSize_eq {K e r : ℕ} (hr : 1 ≤ r) (hre : r ≤ e) (heK : e ≤ K) :
    clusterSize K e r = if r ≤ K % e then K / e + 1 else K / e := by
  have he : 0 < e := by omega
  rw [clusterSize_eq_aux hr hre (by omega)]
  have hK := Nat.div_add_mod K e
  have hs := Nat.mod_lt K he
  set q := K / e
  set s := K % e
  have hq : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hK; omega
    · exact h
  split_ifs with h
  · congr 1
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]; omega
    · rw [add_mul, one_mul, mul_comm]; omega
  · obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [hq'] at hK ⊢
    congr 1
    apply Nat.div_eq_of_lt_le
    · rw [mul_add, mul_one] at hK; rw [mul_comm]; omega
    · rw [mul_add, mul_one] at hK; rw [add_mul, one_mul, mul_comm]; omega

theorem clusterSize_self {K e : ℕ} (he : 1 ≤ e) (heK : e ≤ K) : clusterSize K e e = K / e := by
  rw [clusterSize_eq he le_rfl heK, if_neg (by have := Nat.mod_lt K (by omega : 0 < e); omega)]

theorem sum_cluster (f : ℕ → ℕ) {K e : ℕ} (he : 1 ≤ e) (heK : e ≤ K) :
    ∑ r ∈ Icc 1 (e - 1), f (clusterSize K e r) =
      K % e * f (K / e + 1) + (e - 1 - K % e) * f (K / e) := by
  have hs := Nat.mod_lt K (by omega : 0 < e)
  have h1 : ∀ r ∈ Icc 1 (e - 1), f (clusterSize K e r) =
      if r ≤ K % e then f (K / e + 1) else f (K / e) := by
    intro r hr
    have hr' := mem_Icc.mp hr
    rw [clusterSize_eq hr'.1 (by omega) heK]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul,
    smul_eq_mul]
  have c1 : (Icc 1 (e - 1)).filter (fun r => r ≤ K % e) = Icc 1 (K % e) := by
    ext r; simp only [mem_filter, mem_Icc]; omega
  have c2 : (Icc 1 (e - 1)).filter (fun r => ¬ r ≤ K % e) = Ioc (K % e) (e - 1) := by
    ext r; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
  rw [c1, c2, Nat.card_Icc, Nat.card_Ioc, Nat.add_sub_cancel]

theorem Wsum_eq {K e : ℕ} (he : 1 ≤ e) (heK : e ≤ K) :
    Wsum K e = K % e * cW (K / e + 1) + (e - 1 - K % e) * cW (K / e) + cW' (K / e) := by
  unfold Wsum; rw [sum_cluster cW he heK, clusterSize_self he heK]

theorem Bsum_eq {K e : ℕ} (he : 1 ≤ e) (heK : e ≤ K) :
    Bsum K e = K % e * cT (K / e + 1) + (e - 1 - K % e) * cT (K / e) + cT' (K / e) := by
  unfold Bsum; rw [sum_cluster cT he heK, clusterSize_self he heK]

/-- The chord form of `B` (Lemma 6.1). -/
theorem Bsum_real {K e : ℕ} (he : 1 ≤ e) (heK : e ≤ K) :
    (Bsum K e : ℝ) = K * ((cT (K / e + 1) : ℝ) - cT (K / e)) +
      e * (((K / e : ℕ) + 1) * (cT (K / e) : ℝ) - (K / e : ℕ) * cT (K / e + 1)) +
      ((cT' (K / e) : ℝ) - cT (K / e)) := by
  rw [Bsum_eq he heK]
  have hK := Nat.div_add_mod K e
  have hs := Nat.mod_lt K (by omega : 0 < e)
  have hKr : (K : ℝ) = e * (K / e : ℕ) + (K % e : ℕ) := by exact_mod_cast hK.symm
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
    Nat.cast_sub (by omega), hKr]
  push_cast
  ring

/-! ### The costs `c` and `c̃` -/

theorem cT_succ_succ {m : ℕ} (hm : 3 ≤ m) : cT (m + 2) = cT m + m + 5 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  unfold cT
  rw [show n + 1 + 2 - 1 = n + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ,
    show n + 1 - 1 = n by omega]
  have h : ∀ j ∈ range n, max 1 (n + 1 + 2 + 2 - 2 * (j + 1)) = max 1 (n + 1 + 2 - 2 * j) :=
    fun j _ => by congr 1; omega
  rw [Finset.sum_congr rfl h]
  rw [show max 1 (n + 1 + 2 + 2 - 2 * (n + 1)) = 1 by omega,
    show max 1 (n + 1 + 2 + 2 - 2 * 0) = n + 5 by omega]
  omega

theorem cT_bound (m : ℕ) : 4 * cT m ≤ (m + 3) ^ 2 + 2 * m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h5 : m ≤ 4
    · interval_cases m <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      have hk := ih k (by omega)
      rw [cT_succ_succ (by omega)]
      nlinarith

theorem cT_closed {m : ℕ} (hm : 4 ≤ m) : cT m = (m + 3) ^ 2 / 4 + (m - 2) / 2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h5 : m ≤ 5
    · interval_cases m <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      rw [cT_succ_succ (by omega), ih k (by omega) (by omega)]
      have e1 : (k + 2 + 3) ^ 2 = (k + 3) ^ 2 + 4 * (k + 4) := by ring
      rw [e1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 4)]
      omega

theorem cT_mono (m : ℕ) : cT m ≤ cT (m + 1) := by
  unfold cT
  have h1 : ∑ j ∈ range (m - 1), max 1 (m + 2 - 2 * j) ≤ ∑ j ∈ range (m - 1), max 1 (m + 1 + 2 - 2 * j) :=
    Finset.sum_le_sum fun j _ => max_le_max le_rfl (by omega)
  have h2 : ∑ j ∈ range (m - 1), max 1 (m + 1 + 2 - 2 * j) ≤ ∑ j ∈ range (m + 1 - 1), max 1 (m + 1 + 2 - 2 * j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) (fun _ _ _ => Nat.zero_le _)
  omega

theorem cT'_le (m : ℕ) : cT' m ≤ cT m + 2 := by
  rcases m with _ | n
  · simp [cT', cT]
  · unfold cT' cT
    rw [Finset.sum_range_succ, show n + 1 - 1 = n by omega]
    have : max 1 (n + 1 + 2 - 2 * n) ≤ 3 := by omega
    omega

theorem cW_le_cT (m : ℕ) : cW m ≤ cT m := by
  unfold cW cT
  have := Finset.sum_le_sum (s := range (m - 1)) fun j _ => (le_max_right 1 (m + 2 - 2 * j))
  omega

theorem cW'_le_cT' (m : ℕ) : cW' m ≤ cT' m := by
  unfold cW' cT'
  exact Finset.sum_le_sum fun j _ => le_max_right 1 _

theorem Wsum_le_Bsum (K e : ℕ) : Wsum K e ≤ Bsum K e := by
  unfold Wsum Bsum
  have h1 := Finset.sum_le_sum (s := Icc 1 (e - 1)) fun r _ => cW_le_cT (clusterSize K e r)
  have h2 := cW'_le_cT' (clusterSize K e e)
  omega

/-! ### Segment bounds -/

/-- `W + 4e ≤ 4K + 3` for `K/4 < e ≤ K` (all clusters have size `≤ 4`, where `c(m) = 4m − 4`). -/
theorem Wsum_small {K e : ℕ} (he : 1 ≤ e) (heK : e ≤ K) (h4 : K < 4 * e) : Wsum K e + 4 * e ≤ 4 * K + 3 := by
  rw [Wsum_eq he heK]
  have hK := Nat.div_add_mod K e
  have hs := Nat.mod_lt K (by omega : 0 < e)
  have hq3 : K / e ≤ 3 := by
    by_contra h
    have : e * 4 ≤ e * (K / e) := Nat.mul_le_mul_left e (by omega)
    omega
  have hq1 : 1 ≤ K / e := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  generalize K / e = q at hK hq3 hq1 ⊢
  generalize K % e = s at hK hs ⊢
  interval_cases q
  · simp only [show cW 2 = 4 by decide, show cW 1 = 0 by decide, show cW' 1 = 3 by decide] at *; omega
  · simp only [show cW 3 = 8 by decide, show cW 2 = 4 by decide, show cW' 2 = 6 by decide] at *; omega
  · simp only [show cW 4 = 12 by decide, show cW 3 = 8 by decide, show cW' 3 = 9 by decide] at *; omega

/-- `B ≤ e c̃(q+1) + 2`, hence `4 e B ≤ K² + 10 K e + 18 e² + 8 e`. -/
theorem four_mul_Bsum_le {K e : ℕ} (he : 1 ≤ e) (heK : e ≤ K) :
    4 * e * Bsum K e ≤ K ^ 2 + 10 * K * e + 18 * e ^ 2 + 8 * e := by
  have hs := Nat.mod_lt K (by omega : 0 < e)
  have hB : Bsum K e ≤ e * cT (K / e + 1) + 2 := by
    rw [Bsum_eq he heK]
    have h1 := cT_mono (K / e)
    have h2 := cT'_le (K / e)
    have h3 : (e - 1 - K % e) * cT (K / e) ≤ (e - 1 - K % e) * cT (K / e + 1) :=
      Nat.mul_le_mul_left _ h1
    have h4 : K % e * cT (K / e + 1) + (e - 1 - K % e) * cT (K / e + 1) + cT (K / e + 1) =
        e * cT (K / e + 1) := by
      rw [← add_mul, ← Nat.succ_mul]; congr 1; omega
    omega
  have hc := cT_bound (K / e + 1)
  have hq : e * (K / e) ≤ K := Nat.mul_div_le K e
  generalize K / e = q at hB hc hq
  generalize cT (q + 1) = c at hB hc
  have hq2 : (e * q) ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hq 2
  have : 4 * e * Bsum K e ≤ e * (e * (4 * c)) + 8 * e := by nlinarith
  nlinarith

end LucasB.Cost
