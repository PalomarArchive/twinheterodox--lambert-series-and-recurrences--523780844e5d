module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasB.Even.Val

@[expose] public section

/-!
# Lemma 4.2(a) of [P] in algebraic form (`d` even)

Let `ω` be a primitive `d`-th root of unity, `d` even, `τ = X`, and `ℓ_k = τ^{2k+1}/(1 − τ^{2k+1})`
(so `ν_k = k(k+1) ℓ_k`).  If `h` has regular coefficients and `wt_z(h) ≥ m` (`Wt` of `h(z(1+t))`) at
every point `z = ω^{2σ}`, then `v(∑_k h_k ℓ_k) ≥ m` (`vge_sum_ell`).  Consequently
`v(L(q)) ≥ n − 2` if `wt_z(q) ≥ n` at every `z = ω^{2σ}` (`vge_Lpoly`), since `L(q) = ∑ (θ(θ+1)q)_k ℓ_k`.

Proof (no exponentials, no `J`-term since `ω^{2k+1} ≠ 1`): with `λ = τ/ω`, `y = ω^{2k+1}`,
`δ_k = λ^{2k+1} − 1` (`v(δ_k) ≥ 1`),
`ℓ_k ≡ −1 + ∑_{j<M} y^j/(1−y)^{j+1} δ_k^j  (mod π^M)` (geometric series, `ell_expand`).
The coefficient `y^j/(1 − y)^{j+1}` is a polynomial in `y = ω^{2k+1}` (`Qpol`), so the `j`-th sum is a
combination of `∑_k h_k z^k δ_k^j` with `z = ω^{2σ}`; expanding `δ_k^j` binomially this is a combination
of `λ^r h(z λ^{2r})`, and `h(z λ^{2r}) = h(z(1 + t'))` with `t' = λ^{2r} − 1` has valuation `≥ m`.
-/

open Polynomial Finset

namespace LucasB.Even

open LucasInd LucasInd.Denom

variable (c₃ c₁ : ℤ)

local notation "Xr" => (RatFunc.X : RatFunc ℂ)

/-- `ℓ_k = α_k/(1 − α_k)`, `α_k = τ^{2k+1}`. -/
noncomputable def ell (k : ℕ) : RatFunc ℂ := alpha 1 1 Xr k / (1 - alpha 1 1 Xr k)

theorem alpha_one (k : ℕ) : alpha 1 1 Xr k = Xr ^ (2 * k + 1) := by
  simp only [alpha, wpar, Int.cast_one, one_mul]; ring

theorem nu_one (k : ℕ) : nu 1 1 c₃ c₁ Xr k = ((c₃ : RatFunc ℂ) * ((k : RatFunc ℂ) * ((k : RatFunc ℂ) + 1)) + c₁) * ell k := by
  rw [nu, ell, mul_div_assoc]

/-- `y^j/(1 − y)^{j+1}`. -/
noncomputable def gco (j : ℕ) (y : ℂ) : ℂ := y ^ j / (1 - y) ^ (j + 1)

/-- On the `d`-th roots of unity `≠ 1`, `1/(1 − y)` is the polynomial `−(1/d) ∑_{c<d} (c+1) y^c`. -/
noncomputable def Pinv (d : ℕ) : ℂ[X] := C (-(d : ℂ)⁻¹) * ∑ c ∈ range d, C ((c : ℂ) + 1) * X ^ c

noncomputable def Qpol (d j : ℕ) : ℂ[X] := X ^ j * Pinv d ^ (j + 1)

theorem one_sub_mul_sum (y : ℂ) (n : ℕ) :
    (1 - y) * ∑ c ∈ range n, ((c : ℂ) + 1) * y ^ c = ∑ c ∈ range n, y ^ c - n * y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ]
    push_cast
    ring

theorem Pinv_eval {d : ℕ} (hd : 0 < d) {y : ℂ} (hy : y ^ d = 1) (hy1 : y ≠ 1) :
    (Pinv d).eval y = (1 - y)⁻¹ := by
  have hgeom : ∑ c ∈ range d, y ^ c = 0 := by
    rw [geom_sum_eq hy1, hy, sub_self, zero_div]
  have h1 := one_sub_mul_sum y d
  rw [hgeom, hy, zero_sub, mul_one] at h1
  have hy' : (1 - y) ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [Pinv, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X]
  apply eq_inv_of_mul_eq_one_left
  rw [mul_assoc, mul_comm _ (1 - y), h1]
  field_simp

theorem Qpol_eval {d : ℕ} (hd : 0 < d) {y : ℂ} (hy : y ^ d = 1) (hy1 : y ≠ 1) (j : ℕ) :
    (Qpol d j).eval y = gco j y := by
  rw [Qpol, eval_mul, eval_pow, eval_pow, eval_X, Pinv_eval hd hy hy1, gco, inv_pow, div_eq_mul_inv]

section Root

variable {ω : ℂ} {d : ℕ}

/-- `λ = τ/ω`. -/
noncomputable def lam (ω : ℂ) : RatFunc ℂ := Xr * RatFunc.C ω⁻¹

theorem algebraMap_ne_zero_of_eval {f : ℂ[X]} (hf : f.eval ω ≠ 0) :
    algebraMap ℂ[X] (RatFunc ℂ) f ≠ 0 := by
  apply RatFunc.algebraMap_ne_zero
  rintro rfl
  exact hf (by simp)

theorem lam_pow_sub_one (hω0 : ω ≠ 0) (n : ℕ) : VGe ω (lam ω ^ n - 1) 1 := by
  have he : lam ω ^ n - 1 = algebraMap ℂ[X] (RatFunc ℂ) ((X * C ω⁻¹) ^ n - 1) := by
    simp only [lam, map_sub, map_pow, map_mul, map_one, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
  rw [he]
  exact vge_one_of_eval_eq_zero _ (by
    simp only [eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_one, mul_inv_cancel₀ hω0,
      one_pow, sub_self])

theorem lam_mem : lam ω ∈ regularAt ω :=
  (regularAt ω).mul_mem (base_mem_regularAt ω) (C_mem_regularAt ω _)

theorem X_eq_lam (hω0 : ω ≠ 0) : Xr = RatFunc.C ω * lam ω := by
  rw [lam, mul_left_comm, ← map_mul, mul_inv_cancel₀ hω0, map_one, mul_one]

theorem one_sub_X_pow (n : ℕ) :
    1 - Xr ^ n = algebraMap ℂ[X] (RatFunc ℂ) (1 - X ^ n) := by
  simp [RatFunc.algebraMap_X]

variable (hω : IsPrimitiveRoot ω d) (hd0 : 0 < d) (hd2 : 2 ∣ d)
include hω hd0 hd2

omit hd0 in
theorem odd_pow_ne_one (k : ℕ) : ω ^ (2 * k + 1) ≠ 1 := by
  intro h
  have h1 := (hω.pow_eq_one_iff_dvd _).mp h
  have := dvd_trans hd2 h1
  omega

omit hd2 in
theorem ne_zero_of_prim : ω ≠ 0 := hω.ne_zero hd0.ne'

omit hd0 in
theorem one_sub_X_odd_ne (k : ℕ) : (1 : RatFunc ℂ) - Xr ^ (2 * k + 1) ≠ 0 := by
  rw [one_sub_X_pow]
  apply algebraMap_ne_zero_of_eval (ω := ω)
  simpa [sub_eq_zero] using (odd_pow_ne_one hω hd2 k).symm

omit hd0 in
theorem inv_one_sub_X_odd_mem (k : ℕ) : ((1 : RatFunc ℂ) - Xr ^ (2 * k + 1))⁻¹ ∈ regularAt ω := by
  rw [one_sub_X_pow]
  apply inv_polynomial_mem_regularAt
  simpa [sub_eq_zero] using (odd_pow_ne_one hω hd2 k).symm

omit hd0 in
theorem ell_mem (k : ℕ) : ell k ∈ regularAt ω := by
  rw [ell, alpha_one, div_eq_mul_inv]
  exact (regularAt ω).mul_mem ((regularAt ω).pow_mem (base_mem_regularAt ω) _)
    (inv_one_sub_X_odd_mem hω hd2 k)

/-- The geometric expansion of `ℓ_k` modulo `π^M`. -/
theorem ell_expand (k M : ℕ) : ∃ R : RatFunc ℂ, VGe ω R M ∧
    ell k = -1 + ∑ j ∈ range M, RatFunc.C (gco j (ω ^ (2 * k + 1))) *
      (lam ω ^ (2 * k + 1) - 1) ^ j + R := by
  have hω0 := ne_zero_of_prim hω hd0
  set y : ℂ := ω ^ (2 * k + 1) with hy
  set δ : RatFunc ℂ := lam ω ^ (2 * k + 1) - 1 with hδ
  have hy1 : (1 : ℂ) - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (odd_pow_ne_one hω hd2 k))
  set x : RatFunc ℂ := RatFunc.C (y / (1 - y)) * δ with hx
  have hXpow : Xr ^ (2 * k + 1) = RatFunc.C y * (1 + δ) := by
    rw [hδ, X_eq_lam hω0, mul_pow, ← map_pow]; ring
  have hfac : (1 : RatFunc ℂ) - Xr ^ (2 * k + 1) = RatFunc.C (1 - y) * (1 - x) := by
    rw [hXpow, hx, mul_sub, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hy1, map_sub, map_one]
    ring
  have hne := one_sub_X_odd_ne hω hd2 k
  have hA : RatFunc.C (1 - y) ≠ 0 := (_root_.map_ne_zero _).mpr hy1
  have hx1 : (1 : RatFunc ℂ) - x ≠ 0 := by
    intro h0; apply hne; rw [hfac, h0, mul_zero]
  refine ⟨x ^ M * ((1 : RatFunc ℂ) - Xr ^ (2 * k + 1))⁻¹, ?_, ?_⟩
  · have hxv : VGe ω x 1 := by
      have := vge_mul (vge_C (ω := ω) (y / (1 - y))) (lam_pow_sub_one hω0 (2 * k + 1))
      rw [zero_add] at this
      exact this
    have := vge_mul (vge_pow hxv M) (vge_of_mem (inv_one_sub_X_odd_mem hω hd2 k))
    simpa using this
  · have hterm (j : ℕ) : RatFunc.C (gco j y) * δ ^ j = (RatFunc.C (1 - y))⁻¹ * x ^ j := by
      have hg : gco j y = (1 - y)⁻¹ * (y / (1 - y)) ^ j := by
        rw [gco, div_pow, inv_mul_eq_div, div_div, pow_succ]
      rw [hg, map_mul, map_inv₀, map_pow, hx, mul_pow]
      ring
    simp_rw [hterm]
    rw [← mul_sum]
    have hgeom : (1 - x) * ∑ j ∈ range M, x ^ j = 1 - x ^ M := mul_neg_geom_sum x M
    have hS : ∑ j ∈ range M, x ^ j = (1 - x ^ M) / (1 - x) := by
      rw [← hgeom]; field_simp
    rw [hS, ell, alpha_one]
    have hW : (RatFunc.C (1 - y))⁻¹ * ((1 - x ^ M) / (1 - x)) =
        (1 - x ^ M) / (1 - Xr ^ (2 * k + 1)) := by
      rw [hfac]; field_simp
    rw [hW]
    field_simp
    ring

omit hd2 in
/-- The `j`-th inner sum: `∑_k h_k z^k δ_k^j` has valuation `≥ m` when `wt_z(h) ≥ m`. -/
theorem vge_inner (h : (RatFunc ℂ)[X]) (m : ℤ) (z : ℂ) (hz : Wt ω (h.comp (Tsub z)) m)
    (D : ℕ) (hD : h.natDegree < D) (j : ℕ) :
    VGe ω (∑ k ∈ range D, h.coeff k * RatFunc.C (z ^ k) * (lam ω ^ (2 * k + 1) - 1) ^ j) m := by
  have hω0 := ne_zero_of_prim hω hd0
  have hexp (k : ℕ) : (lam ω ^ (2 * k + 1) - 1) ^ j = ∑ r ∈ range (j + 1),
      (lam ω ^ (2 * k + 1)) ^ r * (-1) ^ (j - r) * (j.choose r : RatFunc ℂ) := by
    rw [sub_eq_add_neg, add_pow]
  have hswap : (∑ k ∈ range D, h.coeff k * RatFunc.C (z ^ k) * (lam ω ^ (2 * k + 1) - 1) ^ j) =
      ∑ r ∈ range (j + 1), ((-1) ^ (j - r) * (j.choose r : RatFunc ℂ) * lam ω ^ r) *
        h.eval (RatFunc.C z * lam ω ^ (2 * r)) := by
    simp_rw [hexp, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    rw [eval_eq_sum_range' hD, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [map_pow, mul_pow, ← pow_mul, ← pow_mul, show (2 * k + 1) * r = r + 2 * r * k by ring,
      pow_add, pow_mul]
    ring
  rw [hswap]
  apply vge_sum
  intro r _
  have hev : h.eval (RatFunc.C z * lam ω ^ (2 * r)) =
      (h.comp (Tsub z)).eval (lam ω ^ (2 * r) - 1) := by
    rw [eval_Tsub_comp]; ring_nf
  rw [hev]
  have hcoef : VGe ω ((-1) ^ (j - r) * (j.choose r : RatFunc ℂ) * lam ω ^ r) 0 :=
    vge_of_mem ((regularAt ω).mul_mem ((regularAt ω).mul_mem
      ((regularAt ω).pow_mem ((regularAt ω).neg_mem (regularAt ω).one_mem) _)
      (natCast_mem _ _)) ((regularAt ω).pow_mem lam_mem _))
  exact vge_mul' hcoef (vge_eval_of_wt hz (lam_pow_sub_one hω0 _)) (by omega)

/-- **Lemma 4.2(a)** (form for `h = θ(θ+1)q`). -/
theorem vge_sum_ell (h : (RatFunc ℂ)[X]) (hh : ∀ k, h.coeff k ∈ regularAt ω) (m : ℤ)
    (hW : ∀ σ : ℕ, Wt ω (h.comp (Tsub (ω ^ (2 * σ)))) m) (D : ℕ) (hD : h.natDegree < D) :
    VGe ω (∑ k ∈ range D, h.coeff k * ell k) m := by
  by_cases hm : m ≤ 0
  · exact vge_mono (vge_sum _ _ fun k _ =>
      vge_of_mem ((regularAt ω).mul_mem (hh k) (ell_mem hω hd2 k))) hm
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = M := ⟨m.toNat, by omega⟩
  choose R hR hell using fun k => ell_expand hω hd0 hd2 k M
  have hsplit : ∑ k ∈ range D, h.coeff k * ell k =
      -h.eval 1 + ∑ j ∈ range M, ∑ k ∈ range D,
        h.coeff k * RatFunc.C (gco j (ω ^ (2 * k + 1))) * (lam ω ^ (2 * k + 1) - 1) ^ j +
      ∑ k ∈ range D, h.coeff k * R k := by
    rw [eval_eq_sum_range' hD, sum_comm, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [hell k, mul_add, mul_add, mul_sum]
    simp only [one_pow, mul_one, mul_neg, mul_assoc]
  rw [hsplit]
  refine vge_add (vge_add (vge_neg ?_) (vge_sum _ _ fun j _ => ?_))
    (vge_sum _ _ fun k _ => by simpa using vge_mul (vge_of_mem (hh k)) (hR k))
  · have h0 := vge_eval_of_wt (hW 0) (vge_zero (ω := ω) 1)
    simpa [Tsub] using h0
  · -- the coefficient is a polynomial in `ω^{2k+1}`
    have hpoly (k : ℕ) : gco j (ω ^ (2 * k + 1)) = ∑ σ ∈ range ((Qpol d j).natDegree + 1),
        (Qpol d j).coeff σ * ω ^ σ * (ω ^ (2 * σ)) ^ k := by
      have hyd : (ω ^ (2 * k + 1)) ^ d = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
      rw [← Qpol_eval hd0 hyd (odd_pow_ne_one hω hd2 k), eval_eq_sum_range]
      apply sum_congr rfl
      intro σ _
      rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
      congr 2
      ring
    have hre : ∑ k ∈ range D,
        h.coeff k * RatFunc.C (gco j (ω ^ (2 * k + 1))) * (lam ω ^ (2 * k + 1) - 1) ^ j =
        ∑ σ ∈ range ((Qpol d j).natDegree + 1), RatFunc.C ((Qpol d j).coeff σ * ω ^ σ) *
          ∑ k ∈ range D, h.coeff k * RatFunc.C ((ω ^ (2 * σ)) ^ k) *
            (lam ω ^ (2 * k + 1) - 1) ^ j := by
      simp_rw [hpoly, map_sum, mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro σ _
      apply sum_congr rfl
      intro k _
      simp only [map_mul]
      ring
    rw [hre]
    exact vge_sum _ _ fun σ _ => by
      have := vge_mul (vge_C (ω := ω) ((Qpol d j).coeff σ * ω ^ σ))
        (vge_inner hω hd0 h M _ (hW σ) D hD j)
      rw [zero_add] at this
      exact this

/-- `v(L(q)) ≥ n − 2` if `wt_z(q) ≥ n` at every `z = ω^{2σ}` ([P] Lemma 4.2(a)). -/
theorem vge_Lpoly (q : (RatFunc ℂ)[X]) (hq : ∀ k, q.coeff k ∈ regularAt ω) (n : ℤ)
    (hW : ∀ σ : ℕ, Wt ω (q.comp (Tsub (ω ^ (2 * σ)))) n) : VGe ω (Lpoly 1 1 c₃ c₁ Xr q) (n - 2) := by
  set h := C (c₃ : RatFunc ℂ) * (theta (theta q) + theta q) +
    C (c₁ : RatFunc ℂ) * q with hh
  have hcoeff (k : ℕ) : h.coeff k =
      q.coeff k * ((c₃ : RatFunc ℂ) * ((k : RatFunc ℂ) * (k + 1)) + c₁) := by
    simp only [hh, coeff_add, coeff_C_mul, theta_coeff]
    ring
  have hdeg : h.natDegree < q.natDegree + 1 := by
    apply Nat.lt_succ_of_le
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hcoeff, coeff_eq_zero_of_natDegree_lt hN, zero_mul]
  have hL : Lpoly 1 1 c₃ c₁ Xr q = ∑ k ∈ range (q.natDegree + 1), h.coeff k * ell k := by
    rw [Lpoly_eq_sum_range Xr q _ (Nat.lt_succ_self _)]
    apply sum_congr rfl
    intro k _
    rw [hcoeff, nu_one]; ring
  rw [hL]
  apply vge_sum_ell hω hd0 hd2 h (fun k => by
    rw [hcoeff]
    exact (regularAt ω).mul_mem (hq k) ((regularAt ω).add_mem
      ((regularAt ω).mul_mem (intCast_mem _ _) ((regularAt ω).mul_mem (natCast_mem _ k)
      ((regularAt ω).add_mem (natCast_mem _ k) (regularAt ω).one_mem))) (intCast_mem _ _))) _ _ _ hdeg
  intro σ
  simp only [hh, add_comp, mul_comp, C_comp]
  have h1 := wt_theta_comp (hW σ)
  have h2 := wt_add (wt_theta_comp h1) (wt_mono h1 (by omega))
  exact wt_add (wt_mono (wt_mul (wt_C (vge_intCast c₃)) h2) (by omega))
    (wt_mono (wt_mul (wt_C (vge_intCast c₁)) (hW σ)) (by omega))

end Root

end LucasB.Even
