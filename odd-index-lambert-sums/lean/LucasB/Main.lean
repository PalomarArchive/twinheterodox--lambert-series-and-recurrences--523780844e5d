module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasB.Statements
public import LucasB.Recip
public import LucasInd.Thresholds
public import LucasInd.Analytic.All
public import LucasInd.NonVan.Nonvanishing
public import LucasInd.Denom.Specialization

@[expose] public section

/-!
# Assembly ([P] §7)

`irrational_mixed_of` derives `Irrational (XiR 1 1 c₃ c₁ ((b : ℝ)⁻¹))` from the three new frozen ingredients and the
reused `LucasU` ingredients (`decayBound`, `nonvanishing`) at `ε = 1`, `t = 1/b`.

Suppose `Ξ_b = u/m`.  For each `K`, `y_K = m^K b^{−G(K)} C_K(b) Δ_K(Ξ_b)` is an integer: every
coefficient `c` of `Δ_K` satisfies `b^{−G} C_K(b) c ∈ ℤ`, because `C_K(b) c ∈ ℤ[1/b]`
(`IntegralityNew c₃ c₁` and `CKnew_recip`) and `v_p(c) ≥ G v_p(b)` for `p ∣ b` (`BAdicContent`).  For the
infinitely many `K` with `Δ_K(Ξ_b) ≠ 0` it is nonzero, but
`log |y_K| ≤ (1055/1000 − 5/6 − 2/9) K³ log b + O(K² log² K) = −K³ log b / 1800 + O(K² log² K)`.
-/

open Polynomial Finset Filter Topology

namespace LucasB

open LucasInd

/-! ### The point `t = 1/b` -/

theorem good_inv {b : ℕ} (hb : 2 ≤ b) : Good 1 1 ((b : ℝ)⁻¹) := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨Or.inl rfl, Or.inl rfl, by positivity, ?_⟩
  have hφ2 : Real.goldenRatio ≤ 2 := by
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  exact inv_anti₀ Real.goldenRatio_pos (hφ2.trans hb')

variable (c₃ c₁ : ℤ)

theorem Delta_cast {b : ℕ} (K : ℕ) :
    (Delta 1 1 c₃ c₁ ((b : ℚ)⁻¹) K).map (Rat.castHom ℝ) = Delta 1 1 c₃ c₁ ((b : ℝ)⁻¹) K := by
  rw [LucasInd.Denom.Specialization.map_Delta (Or.inl rfl) (Rat.castHom ℝ) ((b : ℚ)⁻¹) K]
  simp

/-! ### Integers from `p`-adic valuations -/

/-- A rational `r` with `r b^M ∈ ℤ` and `v_p(r) ≥ 0` for every prime `p ∣ b` is an integer. -/
theorem isInt_of_padic (r : ℚ) {b : ℕ} (M : ℕ) (w : ℤ) (hw : r * (b : ℚ) ^ M = w)
    (hv : ∀ p : ℕ, p.Prime → p ∣ b → r ≠ 0 → 0 ≤ padicValRat p r) : ∃ z : ℤ, r = z := by
  by_cases hr : r = 0
  · exact ⟨0, by simp [hr]⟩
  refine ⟨r.num, ?_⟩
  by_contra hne
  have hden : r.den ≠ 1 := fun h => hne (by rw [← Rat.num_div_den r, h]; simp)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hden
  -- `r.den ∣ b^M`
  have hdvd : r.den ∣ b ^ M := by
    have h1 : (r.num : ℚ) * (b : ℚ) ^ M = w * r.den := by
      have hnum : (r.num : ℚ) = r * r.den := by rw [Rat.mul_den_eq_num]
      rw [hnum, ← hw]; ring
    have h2 : (r.num * (b : ℤ) ^ M : ℤ) = w * (r.den : ℤ) := by exact_mod_cast h1
    have h3 : (r.den : ℤ) ∣ r.num * (b : ℤ) ^ M := ⟨w, by rw [h2]; ring⟩
    have hcop : IsCoprime (r.den : ℤ) r.num := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact r.reduced
    have := hcop.dvd_of_dvd_mul_left h3
    exact_mod_cast this
  have hpb : p ∣ b := hp.dvd_of_dvd_pow (hpd.trans hdvd)
  have hval := hv p hp hpb hr
  have hpnum : ¬ (p : ℤ) ∣ r.num := by
    intro h
    have : p ∣ Nat.gcd r.num.natAbs r.den :=
      Nat.dvd_gcd (Int.natCast_dvd.mp h) hpd
    rw [r.reduced] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have : padicValRat p r < 0 := by
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValRat]
    have h0 : padicValInt p r.num = 0 := padicValInt.eq_zero_of_not_dvd hpnum
    have h1 : 1 ≤ multiplicity p r.den := one_le_multiplicity_of_dvd r.den_pos.ne' hpd
    rw [h0]; omega
  exact absurd hval (not_le.mpr this)

/-! ### The scaled coefficients are integers -/

theorem aeval_inv_mul_pow_int (A : ℤ[X]) (b : ℕ) (hb : b ≠ 0) :
    ∃ z : ℤ, aeval ((b : ℚ)⁻¹) A * (b : ℚ) ^ A.natDegree = z := by
  refine ⟨∑ k ∈ range (A.natDegree + 1), A.coeff k * (b : ℤ) ^ (A.natDegree - k), ?_⟩
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [aeval_eq_sum_range, Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ A.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [zsmul_eq_mul, mul_assoc, inv_pow, ← div_eq_inv_mul, div_eq_mul_inv, ← pow_sub₀ _ hb0 hk]

theorem aeval_real_eq_cast (b : ℕ) (P : ℤ[X]) :
    aeval ((b : ℝ)⁻¹) P = ((aeval ((b : ℚ)⁻¹) P : ℚ) : ℝ) := by
  have h : ((b : ℝ)⁻¹) = algebraMap ℚ ℝ ((b : ℚ)⁻¹) := by simp
  rw [h, aeval_algebraMap_apply]
  rfl

theorem aeval_nat_rat_eq_int (b : ℕ) (P : ℤ[X]) :
    aeval (b : ℚ) P = ((aeval (b : ℤ) P : ℤ) : ℚ) := by
  have h : (b : ℚ) = algebraMap ℤ ℚ (b : ℤ) := by simp
  rw [h, aeval_algebraMap_apply]
  rfl

theorem scaled_coeff_int {b : ℕ} (hb : 2 ≤ b) (hB : BAdicContent c₃ c₁ b) (hI : IntegralityNew c₃ c₁) (K i : ℕ) :
    ∃ z : ℤ, ((b : ℚ) ^ Gc K)⁻¹ * aeval (b : ℚ) (CKnew K) * (Delta 1 1 c₃ c₁ ((b : ℚ)⁻¹) K).coeff i = z := by
  set c := (Delta 1 1 c₃ c₁ ((b : ℚ)⁻¹) K).coeff i with hc
  have hb0 : b ≠ 0 := by omega
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨n, A, hA⟩ := hI K i
  have hτ0 : ((b : ℝ)⁻¹) ≠ 0 := by positivity
  have hτabs : |(b : ℝ)⁻¹| ≠ 1 := by
    rw [abs_of_pos (by positivity)]
    exact (inv_lt_one_of_one_lt₀ (by linarith)).ne
  have hreal := hA ((b : ℝ)⁻¹) hτ0 (pow_ne_one_of_abs_ne_one hτabs)
  have hcoef : (Delta 1 1 c₃ c₁ ((b : ℝ)⁻¹) K).coeff i = (c : ℝ) := by
    rw [← Delta_cast c₃ c₁ K, coeff_map]; rfl
  rw [hcoef, aeval_real_eq_cast, aeval_real_eq_cast] at hreal
  have hq : aeval ((b : ℚ)⁻¹) (CKnew K) * c = aeval ((b : ℚ)⁻¹) A * (b : ℚ) ^ n := by
    have hτn : ((b : ℝ)⁻¹) ^ n = (((b : ℚ)⁻¹ ^ n : ℚ) : ℝ) := by push_cast; rfl
    rw [hτn] at hreal
    have : ((aeval ((b : ℚ)⁻¹) (CKnew K) * c : ℚ) : ℝ) =
        ((aeval ((b : ℚ)⁻¹) A / (b : ℚ)⁻¹ ^ n : ℚ) : ℝ) := by rw [Rat.cast_mul, Rat.cast_div]; exact hreal
    rw [Rat.cast_inj] at this
    rw [this, inv_pow, div_inv_eq_mul]
  obtain ⟨N, s, hs, hrec⟩ := CKnew_recip b K hb
  obtain ⟨z0, hz0⟩ := aeval_inv_mul_pow_int A b hb0
  have hs' : s = 1 ∨ s = -1 := by
    have : s * s = 1 := by rw [← sq]; exact hs
    exact mul_self_eq_one_iff.mp this
  obtain ⟨si, hsi⟩ : ∃ si : ℤ, (si : ℚ) = s := by
    rcases hs' with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  set CKb := aeval (b : ℚ) (CKnew K) with hCKb
  have key : CKb * c * (b : ℚ) ^ A.natDegree = (si * (b : ℤ) ^ (N + n) * z0 : ℤ) := by
    push_cast
    rw [hsi, ← hz0, hrec, pow_add]
    calc s * (b : ℚ) ^ N * aeval ((b : ℚ)⁻¹) (CKnew K) * c * (b : ℚ) ^ A.natDegree
        = s * (b : ℚ) ^ N * (aeval ((b : ℚ)⁻¹) (CKnew K) * c) * (b : ℚ) ^ A.natDegree := by ring
      _ = _ := by rw [hq]; ring
  refine isInt_of_padic _ (b := b) (Gc K + A.natDegree) (si * (b : ℤ) ^ (N + n) * z0) ?_ ?_
  · rw [← key, pow_add]
    field_simp
  · intro p hp hpb hr
    have : Fact p.Prime := ⟨hp⟩
    have hcne : c ≠ 0 := by intro h; apply hr; rw [h, mul_zero]
    have hCKne : CKb ≠ 0 := by intro h; apply hr; rw [h, mul_zero, zero_mul]
    have hbpow : ((b : ℚ) ^ Gc K)⁻¹ ≠ 0 := by positivity
    rw [padicValRat.mul (mul_ne_zero hbpow hCKne) hcne, padicValRat.mul hbpow hCKne,
      padicValRat.inv, padicValRat.pow (q := (b : ℚ)), padicValRat.of_nat]
    have hCKint : 0 ≤ padicValRat p CKb := by
      rw [hCKb, aeval_nat_rat_eq_int, padicValRat.of_int]
      exact_mod_cast Nat.zero_le _
    have hBc := hB K i p hp hpb hcne
    rw [← hc] at hBc
    have hcast : ((Gc K * multiplicity p b : ℕ) : ℤ) = (Gc K : ℤ) * (multiplicity p b : ℤ) := by push_cast; ring
    rw [hcast] at hBc
    linarith

/-! ### The final estimate -/

theorem Gc_lower (K : ℕ) (hK : 1 ≤ K) : (5 : ℝ) / 6 * (K : ℝ) ^ 3 ≤ (Gc K : ℝ) := by
  have hle : K * (K + 1) * (K + 2) / 6 ≤ K ^ 2 * (K + 1) :=
    Nat.div_le_of_le_mul (by nlinarith)
  have hdiv : ((K * (K + 1) * (K + 2) / 6 : ℕ) : ℝ) ≤ ((K * (K + 1) * (K + 2) : ℕ) : ℝ) / 6 :=
    Nat.cast_div_le
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  unfold Gc
  rw [Nat.cast_sub hle]
  push_cast at hdiv ⊢
  nlinarith

/-- `C_K(b) > 0` for `b ≥ 2`. -/
theorem CKnew_pos (b K : ℕ) (hb : 2 ≤ b) : 0 < aeval (b : ℝ) (CKnew K) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  unfold CKnew
  rw [map_prod]
  refine Finset.prod_pos fun d _ => ?_
  rw [map_pow]
  refine pow_pos ?_ _
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact cyclotomic_pos' d hb1

/-- The integer `y_K = m^K b^{−G} C_K(b) Δ_K(u/m)`. -/
theorem yK_int {b : ℕ} (hb : 2 ≤ b) (hB : BAdicContent c₃ c₁ b) (hI : IntegralityNew c₃ c₁) (r : ℚ) (K : ℕ) :
    ∃ y : ℤ, (y : ℝ) = (r.den : ℝ) ^ K * ((b : ℝ) ^ Gc K)⁻¹ * aeval (b : ℝ) (CKnew K) *
      (Delta 1 1 c₃ c₁ ((b : ℝ)⁻¹) K).eval (r : ℝ) := by
  choose z hz using scaled_coeff_int c₃ c₁ hb hB hI K
  set P := Delta 1 1 c₃ c₁ ((b : ℚ)⁻¹) K
  have hdeg : P.natDegree < K + 1 := Nat.lt_succ_of_le (natDegree_Delta_le 1 1 c₃ c₁ _ K)
  refine ⟨∑ i ∈ range (K + 1), z i * r.num ^ i * (r.den : ℤ) ^ (K - i), ?_⟩
  -- move everything to `ℚ`
  have hev : (Delta 1 1 c₃ c₁ ((b : ℝ)⁻¹) K).eval (r : ℝ) = ((P.eval r : ℚ) : ℝ) := by
    rw [← Delta_cast c₃ c₁ K, eval_map, show (r : ℝ) = Rat.castHom ℝ r from rfl, eval₂_hom]; rfl
  have hCK : aeval (b : ℝ) (CKnew K) = ((aeval (b : ℚ) (CKnew K) : ℚ) : ℝ) := by
    have h : (b : ℝ) = algebraMap ℚ ℝ (b : ℚ) := by simp
    rw [h, aeval_algebraMap_apply]; rfl
  rw [hev, hCK]
  have hgoal : ((∑ i ∈ range (K + 1), z i * r.num ^ i * (r.den : ℤ) ^ (K - i) : ℤ) : ℚ) =
      (r.den : ℚ) ^ K * ((b : ℚ) ^ Gc K)⁻¹ * aeval (b : ℚ) (CKnew K) * P.eval r := by
    rw [eval_eq_sum_range' hdeg, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
    rw [← hz i]
    have hr : (r.num : ℚ) = r * r.den := by rw [Rat.mul_den_eq_num]
    rw [hr, mul_pow, show (r.den : ℚ) ^ K = (r.den : ℚ) ^ i * (r.den : ℚ) ^ (K - i) by
      rw [← pow_add, Nat.add_sub_cancel' hi']]
    ring
  have h2 := congrArg (fun q : ℚ => (q : ℝ)) hgoal
  rw [← Rat.cast_intCast, h2]
  push_cast
  ring

/-- **Main theorem, conditional form.** -/
theorem irrational_mixed_of {b : ℕ} (hb : 2 ≤ b) (hB : BAdicContent c₃ c₁ b) (hI : IntegralityNew c₃ c₁)
    (hC : CostNew b) (hne : c₃ ≠ 0 ∨ c₁ ≠ 0) : Irrational (XiR 1 1 c₃ c₁ ((b : ℝ)⁻¹)) := by
  rintro ⟨r, hr⟩
  have hG := good_inv hb
  obtain ⟨C1, hC1, hD⟩ := LucasInd.Analytic.decayBound hG c₃ c₁
  have hN := LucasInd.NonVan.nonvanishing hG hne
  obtain ⟨C3, hc⟩ := hC
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hbpos : (0 : ℝ) < b := by linarith
  have hlogb : 0 < Real.log b := Real.log_pos hb1
  have hXi : XiR 1 1 c₃ c₁ ((b : ℝ)⁻¹) = (r : ℝ) := hr.symm
  set m : ℝ := (r.den : ℝ) with hm
  have hmpos : 0 < m := by rw [hm]; exact_mod_cast r.den_pos
  -- eventually the exponent is negative
  set ε : ℝ := Real.log b / 1800 with hε
  have hεpos : 0 < ε := by positivity
  set Mc : ℝ := |Real.log C1| + Real.log m + Real.log b with hMc
  have hev := eventually_log_sq_lt C3 Mc ε hεpos
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨K, hKge, hΔ⟩ := hN (max K0 1)
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hKge
  have hKK0 : K0 ≤ K := le_trans (le_max_left _ _) hKge
  have hlt := hK0 K hKK0
  rw [hXi] at hΔ
  obtain ⟨y, hy⟩ := yK_int c₃ c₁ hb hB hI r K
  have hCKpos := CKnew_pos b K hb
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, eq_comm] at hy
    have : (Delta 1 1 c₃ c₁ ((b : ℝ)⁻¹) K).eval (r : ℝ) = 0 := by
      rcases mul_eq_zero.mp hy with h | h
      · exfalso
        rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact (pow_pos hmpos K).ne' h
          · exact (inv_pos.mpr (pow_pos hbpos _)).ne' h
        · exact hCKpos.ne' h
      · exact h
    exact hΔ this
  have hy1 : (1 : ℝ) ≤ |(y : ℝ)| := by
    have : (1 : ℤ) ≤ |y| := Int.one_le_abs hy0
    exact_mod_cast this
  -- the upper bound
  have hdec := hD K hK1
  rw [hXi] at hdec
  have hcost := hc K hK1
  have hΔpos : 0 < |(Delta 1 1 c₃ c₁ ((b : ℝ)⁻¹) K).eval (r : ℝ)| := abs_pos.mpr hΔ
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hlogy : Real.log |(y : ℝ)| =
      K * Real.log m - Gc K * Real.log b + Real.log (aeval (b : ℝ) (CKnew K)) +
        Real.log |(Delta 1 1 c₃ c₁ ((b : ℝ)⁻¹) K).eval (r : ℝ)| := by
    rw [hy, abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hmpos K),
      abs_of_pos (inv_pos.mpr (pow_pos hbpos _)), abs_of_pos hCKpos,
      Real.log_mul (by positivity) hΔpos.ne', Real.log_mul (by positivity) hCKpos.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv, Real.log_pow]
    ring
  have hlogΔ : Real.log |(Delta 1 1 c₃ c₁ ((b : ℝ)⁻¹) K).eval (r : ℝ)| ≤
      (K : ℝ) ^ 2 * Real.log C1 - 2 * (bK K : ℝ) * Real.log b := by
    have := Real.log_le_log hΔpos hdec
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_inv] at this
    push_cast at this
    linarith
  have hbK := bK_lower K
  have hGc := Gc_lower K hK1
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg (by rw [hm]; exact_mod_cast r.den_pos)
  have hK1r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hK2 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hfinal : Real.log |(y : ℝ)| < 0 := by
    rw [hlogy]
    have hC1 : (K : ℝ) ^ 2 * Real.log C1 ≤ (K : ℝ) ^ 2 * |Real.log C1| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have hlt' : (K : ℝ) ^ 2 * (C3 * (1 + Real.log K) ^ 2 + Mc) < (K : ℝ) ^ 2 * (ε * K) :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    have e1 : (K : ℝ) ^ 2 * (ε * K) = (K : ℝ) ^ 3 * Real.log b / 1800 := by rw [hε]; ring
    have e2 : (K : ℝ) ^ 2 * (C3 * (1 + Real.log K) ^ 2 + Mc) =
        C3 * (K : ℝ) ^ 2 * (1 + Real.log K) ^ 2 + (K : ℝ) ^ 2 * |Real.log C1| +
          (K : ℝ) ^ 2 * Real.log m + (K : ℝ) ^ 2 * Real.log b := by rw [hMc]; ring
    have p1 : (5 / 6 * (K : ℝ) ^ 3) * Real.log b ≤ (Gc K : ℝ) * Real.log b :=
      mul_le_mul_of_nonneg_right hGc hlogb.le
    have p2 : (2 / 9 * ((K : ℝ) ^ 3 - K)) * Real.log b ≤ (2 * (bK K : ℝ)) * Real.log b :=
      mul_le_mul_of_nonneg_right hbK hlogb.le
    have p3 : (K : ℝ) * Real.log m ≤ (K : ℝ) ^ 2 * Real.log m := mul_le_mul_of_nonneg_right hK2 hlogm
    have p4 : (K : ℝ) * Real.log b ≤ (K : ℝ) ^ 2 * Real.log b := mul_le_mul_of_nonneg_right hK2 hlogb.le
    have p5 : 0 ≤ (K : ℝ) ^ 2 * Real.log b := by positivity
    linarith [hcost, hlogΔ, hC1, hlt', e1, e2, p1, p2, p3, p4, p5]
  have := Real.log_nonneg hy1
  linarith

end LucasB
