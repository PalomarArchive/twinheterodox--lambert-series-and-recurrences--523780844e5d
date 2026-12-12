module

public import QChi3.Statements

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

/-! Integrality at integer bases and bounds for the normalization. -/

/- Adapted (Apache-2.0, see `NOTICE_UPLIFT.md`) from uplift-universal's `QCatalan/Main.lean` and
`QCatalan/Asymptotics.lean` (the packaging `rawPK`/`rawEps` → `PK`/`epsK`, with our exponents), and from
`QZeta3/Elementary.lean` (`natDegree_Delta_le`, `Phi_pos`, `CK_pos`, here for `M` poles and integer bases).
`isInt_of_padic` is copied from `LucasB/Main.lean` of telaviv/lucas-b-irrationality, unchanged.
-/

open Polynomial Finset Filter Topology

namespace QChi3

/-! ### Elementary facts -/

theorem Mk_le (K : ℕ) : Mk K ≤ K := by unfold Mk; omega

/-- `deg Δ_{K,M} ≤ K`: every entry of the Hankel matrix is affine in `X`. -/
theorem natDegree_Delta_le (b K M : ℕ) : (Delta b K M).natDegree ≤ K := by
  unfold Delta
  simpa [Fintype.card_fin] using
    Polynomial.natDegree_det_X_add_C_le (hankelLin b K M) (hankelConst b K M)

/-- `Φ_d(b) > 0` for `b ≥ 2`. -/
theorem Phi_pos {b : ℕ} (hb : 2 ≤ b) (d : ℕ) : 0 < Phi b d :=
  cyclotomic_pos' d (by exact_mod_cast (show 1 < b by omega))

/-- `C_K(b) > 0`. -/
theorem CK_pos {b : ℕ} (hb : 2 ≤ b) (K M : ℕ) : 0 < CK b K M := by
  unfold CK
  exact Finset.prod_pos fun d _ => pow_pos (Phi_pos hb d) _

/-- `Φ_d(b)` is prime to `b` for `d ≠ 1` (`Φ_d(b) ≡ Φ_d(0) = 1 mod b`), and `Φ_1(b) = b − 1`. -/
theorem Phi_isCoprime (b d : ℕ) : IsCoprime (Phi b d) (b : ℤ) := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · interval_cases d
    · simpa [Phi] using isCoprime_one_left
    · refine ⟨-1, 1, ?_⟩
      simp [Phi]
  · have hdvd : ((b : ℤ) - 0) ∣ (cyclotomic d ℤ).eval (b : ℤ) - (cyclotomic d ℤ).eval 0 :=
      Polynomial.sub_dvd_eval_sub _ _ _
    rw [sub_zero, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ hd] at hdvd
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨1, -k, ?_⟩
    unfold Phi
    linarith

/-- `C_K(b)` is prime to `b` ([P] §7). (Not needed below: `Integrality` already speaks of `C_K(b)`.) -/
theorem CK_isCoprime (b K M : ℕ) : IsCoprime (CK b K M) (b : ℤ) := by
  unfold CK
  exact IsCoprime.prod_left fun d _ => (Phi_isCoprime b d).pow_left

/-! ### Integers from `p`-adic valuations -/

/-- A rational `r` with `r b^M ∈ ℤ` and `v_p(r) ≥ 0` for every prime `p ∣ b` is an integer.
(Copied from `LucasB/Main.lean` of telaviv/lucas-b-irrationality.) -/
theorem isInt_of_padic (r : ℚ) {b : ℕ} (M : ℕ) (w : ℤ) (hw : r * (b : ℚ) ^ M = w)
    (hv : ∀ p : ℕ, p.Prime → p ∣ b → r ≠ 0 → 0 ≤ padicValRat p r) : ∃ z : ℤ, r = z := by
  by_cases hr : r = 0
  · exact ⟨0, by simp [hr]⟩
  refine ⟨r.num, ?_⟩
  by_contra hne
  have hden : r.den ≠ 1 := fun h => hne (by rw [← Rat.num_div_den r, h]; simp)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hden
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

/-! ### The normalised polynomial -/

/-- `P_K = Δ_{K,M} · C_K(b)/κ^{K−1}`, `M = ⌊7K/8⌋`, `κ^{K−1} = b^{contentExp K M}`. -/
noncomputable def PK (b K : ℕ) : ℚ[X] :=
  Delta b K (Mk K) * C ((CK b K (Mk K) : ℚ) / (b : ℚ) ^ contentExp K (Mk K))

theorem natDegree_PK_le (b K : ℕ) : (PK b K).natDegree ≤ K :=
  (natDegree_mul_C_le _ _).trans (natDegree_Delta_le b K _)

/-- Every normalised coefficient `C_K(b) κ^{−(K−1)} c` is an integer, for any `M ≤ K`. -/
theorem normalized_coeff_int {b : ℕ} (hb : 2 ≤ b) (hB : BAdicContent b) (hI : Integrality b)
    (K M i : ℕ) (hM : M ≤ K) :
    ∃ z : ℤ, (Delta b K M).coeff i * ((CK b K M : ℚ) / (b : ℚ) ^ contentExp K M) = z := by
  set c := (Delta b K M).coeff i with hc
  obtain ⟨m, w, hw⟩ := hI K M i hM
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hbe : (b : ℚ) ^ contentExp K M ≠ 0 := pow_ne_zero _ hbq
  refine isInt_of_padic _ (b := b) (m + contentExp K M) w ?_ ?_
  · rw [← hw, pow_add]
    calc c * ((CK b K M : ℚ) / (b : ℚ) ^ contentExp K M) * ((b : ℚ) ^ m * (b : ℚ) ^ contentExp K M)
        = (CK b K M : ℚ) * c * (b : ℚ) ^ m *
            ((b : ℚ) ^ contentExp K M / (b : ℚ) ^ contentExp K M) := by ring
      _ = (CK b K M : ℚ) * c * (b : ℚ) ^ m := by rw [div_self hbe, mul_one]
  · intro p hp hpb hr
    have : Fact p.Prime := ⟨hp⟩
    have hcne : c ≠ 0 := by intro h; apply hr; rw [h, zero_mul]
    have hCK : (CK b K M : ℚ) ≠ 0 := by
      intro h; apply hr; rw [h, zero_div, mul_zero]
    rw [padicValRat.mul hcne (div_ne_zero hCK hbe), padicValRat.div hCK hbe,
      padicValRat.pow (b : ℚ), padicValRat.of_int, padicValRat.of_nat]
    have hBc := hB K M i p hp hpb hM hcne
    rw [← hc] at hBc
    have hcast : ((contentExp K M * multiplicity p b : ℕ) : ℤ) =
        (contentExp K M : ℤ) * (multiplicity p b : ℤ) := by push_cast; ring
    rw [hcast] at hBc
    have h0 : (0 : ℤ) ≤ padicValInt p (CK b K M) := Int.natCast_nonneg _
    linarith

theorem PK_coeff_den {b : ℕ} (hb : 2 ≤ b) (hB : BAdicContent b) (hI : Integrality b) (K i : ℕ) :
    ((PK b K).coeff i).den = 1 := by
  obtain ⟨z, hz⟩ := normalized_coeff_int hb hB hI K (Mk K) i (Mk_le K)
  rw [PK, coeff_mul_C, hz, Rat.den_intCast]

theorem aj_lower (j : ℕ) : 3 * j * (j + 1) ≤ 8 * aj j + 8 * j := by
  induction j with
  | zero => simp [aj]
  | succ n ih =>
    have h : aj (n + 1) = aj n + eNode ((n + 1 + 1) / 2) := by
      unfold aj
      rw [Finset.sum_Icc_succ_top (by omega)]
    have he : 6 * (n + 1) ≤ 8 * eNode ((n + 1 + 1) / 2) + 8 := by unfold eNode; omega
    rw [h]
    nlinarith

/-- `4 bK K + 4 K² ≥ K³`, i.e. `2 Σ_{j<K} a_j ≥ K³/4 − K²` ([P] Prop 2). -/
theorem bK_lower (K : ℕ) : K ^ 3 ≤ 4 * bK K + 4 * K ^ 2 := by
  induction K with
  | zero => simp
  | succ n ih =>
    have h : bK (n + 1) = bK n + 2 * aj n := by
      unfold bK
      rw [Finset.sum_range_succ]
      ring
    have ha := aj_lower n
    rw [h]
    nlinarith

theorem bK_lower_real (K : ℕ) : (K : ℝ) ^ 3 / 4 - (K : ℝ) ^ 2 ≤ (bK K : ℝ) := by
  have h : ((K ^ 3 : ℕ) : ℝ) ≤ ((4 * bK K + 4 * K ^ 2 : ℕ) : ℝ) := by exact_mod_cast bK_lower K
  push_cast at h
  linarith

/-- `128 · contentExp K M ≥ 147 (K − 1)³` for `M = ⌊7K/8⌋`. -/
theorem contentExp_lower (K : ℕ) : 147 * (K - 1) ^ 3 ≤ 128 * contentExp K (Mk K) := by
  set M := Mk K with hMdef
  set t := K - 1 with ht
  have hM : 7 * t ≤ 8 * M := by rw [hMdef, ht]; unfold Mk; omega
  obtain ⟨h2, hh2⟩ : ∃ h2, h2 = M * (M + 1) / 2 := ⟨_, rfl⟩
  have heven : h2 * 2 = M * (M + 1) := by
    rw [hh2]; exact Nat.div_mul_cancel (Nat.even_mul_succ_self M).two_dvd
  have hcE : contentExp K M = 3 * h2 * t := by rw [hh2, ht]; rfl
  have hsq : 49 * t ^ 2 ≤ 64 * M ^ 2 := by nlinarith
  have hMM : M ^ 2 ≤ M * (M + 1) := by nlinarith
  have hce : 2 * contentExp K M = 3 * (M * (M + 1)) * t := by
    rw [hcE, ← heven]
    ring
  have h1 : 49 * t ^ 2 * t ≤ 64 * (M * (M + 1)) * t := Nat.mul_le_mul_right t (by nlinarith)
  nlinarith

theorem contentExp_lower_real (K : ℕ) (hK : 1 ≤ K) :
    (147 / 128 : ℝ) * ((K : ℝ) ^ 3 - 3 * (K : ℝ) ^ 2) ≤ (contentExp K (Mk K) : ℝ) := by
  have h : ((147 * (K - 1) ^ 3 : ℕ) : ℝ) ≤ ((128 * contentExp K (Mk K) : ℕ) : ℝ) := by
    exact_mod_cast contentExp_lower K
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  push_cast [Nat.cast_sub hK] at h
  nlinarith

end QChi3
