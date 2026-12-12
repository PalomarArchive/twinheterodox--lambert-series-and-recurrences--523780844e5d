module

/- Adapted from LucasInd at 56f890cf97e2e2a2e260929cf6ce8d6b90476014.
   Ported to Lean 4.36 for the odd-index Lambert argument. See LICENSE and NOTICE. -/
/-
Generalised from lean_lucasu LucasU/Analytic/Decay.lean (sign δ of ρ, operator c₃θ(θ+1)+c₁);
the summation and determinant half of that file.
Generalised from lean_fibzeta FibZeta/Analytic/Decay.lean (ε = ±1, general t).
Adapted from uplift-universal-inc/qzeta_3-irrationality, lean/QZeta3/AnalyticEntry.lean,
lean/QZeta3/GeometricTail.lean and lean/QZeta3/AnalyticDeterminant.lean (Apache-2.0, Lean
formalisation by F. Solomon Admasu). Changes: signed nodes `w^m`, `w = εt²`, weights
`(δt)^m`, the operator `c₃θ(θ+1) + c₁`, extra factor `2^{i+j}` in the entry bound, and the
final prefactor packaged as `(4096 (|c₃| + |c₁| + 1))^{K²}`.
-/
public import LucasInd.Analytic.Pointwise

@[expose] public section

/-!
# Real decay (Proposition 2′)

`decayBound_of_fact : DecayBound ε δ c₃ c₁ t`, i.e.
`|Δ_K(Ξ)| ≤ (4096 (|c₃| + |c₁| + 1))^{K²} t^{2 b_K}` for `K ≥ 1`.

Route (PROOF §2, PROOF_INDEP §2): `Δ_K(Ξ) = det[L(B_iB_j/D_K)]`; the `m`-th term of
`L(B_iB_j/D_K)` is `ρ^m (c₃ θ(θ+1)f + c₁ f)(w^m)`, `f = B_iB_jW`.  For `m < R` it vanishes.  For
`m ≥ R` the `c₃` part is `≤ |c₃|(32/3)(i+j+1)² A |w|^{m−R}` (as in LucasU, using `|ρ^m| ≤ 1`)
and the `c₁` part is `≤ |c₁| · 2A · t^m` (using `|ρ|^m = t^m`), `A = 2^{i+j}|w|^{a_i+a_j}`.
Summing, with `∑_{m ≥ R} |w|^{m−R} ≤ 2` and `∑_{m ≥ 1} t^m = t/(1 − t) ≤ 2` (`t ≤ 2/3`):
`|L(B_iB_j/D_K)| ≤ (|c₃| + |c₁|)(64/3)(i+j+1)² A`.
-/

open Polynomial Finset Filter Topology

namespace LucasInd.Analytic

/-! ### Summation over the nodes -/

/-- Geometric tail with its initial terms suppressed. -/
noncomputable def geometricTail (r : ℝ) (R n : ℕ) : ℝ :=
  if R ≤ n + 1 then r ^ ((n + 1) - R) else 0

theorem geometricTail_sum_bound {r : ℝ} (hr0 : 0 < r) (hrhalf : r ≤ 1 / 2) (R : ℕ) :
    Summable (geometricTail r R) ∧ (∑' n : ℕ, geometricTail r R n) ≤ 2 := by
  let G : ℕ → ℝ := fun n => if R ≤ n then r ^ (n - R) else 0
  have hr1 : r < 1 := by linarith
  have hs : HasSum (fun n : ℕ => G (n + R)) (1 - r)⁻¹ := by
    simpa [G] using hasSum_geometric_of_lt_one hr0.le hr1
  have hzero : ∑ i ∈ range R, G i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [G, not_le.mpr (mem_range.mp hi), ite_false]
  have hG : HasSum G (1 - r)⁻¹ := by
    have ht := (hasSum_nat_add_iff (f := G) R).mp hs
    simpa only [hzero, add_zero] using ht
  have ht : Summable (geometricTail r R) := by
    change Summable (fun m : ℕ => G (m + 1))
    exact (summable_nat_add_iff (f := G) 1).mpr hG.summable
  refine ⟨ht, ?_⟩
  have hsplit := hG.summable.sum_add_tsum_nat_add 1
  simp only [sum_range_one, hG.tsum_eq] at hsplit
  have hG0 : 0 ≤ G 0 := by dsimp [G]; split_ifs <;> positivity
  have hinv : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1 - r)]
    linarith
  change (∑' m : ℕ, G (m + 1)) ≤ 2
  linarith

/-- The two-part majorant: a suppressed geometric tail plus a plain geometric series in `s`. -/
theorem abs_tsum_le_two_parts {r s C D : ℝ} (hr0 : 0 < r) (hrhalf : r ≤ 1 / 2)
    (hs0 : 0 ≤ s) (hs : s ≤ 2 / 3) (R : ℕ) {v : ℕ → ℝ} (hv : Summable v)
    (hbound : ∀ n, |v n| ≤ C * geometricTail r R n + D * s ^ (n + 1)) (hC : 0 ≤ C)
    (hD : 0 ≤ D) : |∑' n : ℕ, v n| ≤ 2 * C + 2 * D := by
  obtain ⟨hg, hgsum⟩ := geometricTail_sum_bound hr0 hrhalf R
  have hs1 : s < 1 := by linarith
  have hgeo : HasSum (fun n : ℕ => s ^ (n + 1)) (s * (1 - s)⁻¹) := by
    refine ((hasSum_geometric_of_lt_one hs0 hs1).mul_left s).congr_fun fun n => ?_
    ring
  have hgeo_le : s * (1 - s)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  have ha : Summable (fun n => |v n|) := hv.abs
  have hmaj := (hg.hasSum.mul_left C).add (hgeo.mul_left D)
  calc |∑' n : ℕ, v n| ≤ ∑' n : ℕ, |v n| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := v) (by
          simpa only [Real.norm_eq_abs] using ha)
    _ ≤ C * ∑' n : ℕ, geometricTail r R n + D * (s * (1 - s)⁻¹) :=
        (ha.tsum_le_tsum hbound hmaj.summable).trans_eq hmaj.tsum_eq
    _ ≤ C * 2 + D * 2 := by gcongr
    _ = 2 * C + 2 * D := by ring

variable {ε δ c₃ c₁ : ℤ} {t : ℝ} [hE : Fact (Sign ε)] [hD : Fact (Sign δ)] [hT : Fact (GoodT t)]

omit hE hD hT in
theorem weight_eq_DK_inv (K : ℕ) : rationalWeight (wpar ε t) K = fun x => (DK ε t K x)⁻¹ := by
  funext x
  simp only [rationalWeight, DK, Finset.prod_inv_distrib]

omit hE hD hT in
/-- The entry functions in product form. -/
theorem entry_fun_eq (K i j : ℕ) :
    (fun x => (tripleRootPoly (wpar ε t) i).eval x * (tripleRootPoly (wpar ε t) j).eval x /
        DK ε t K x) =
      (fun x => (tripleRootPoly (wpar ε t) i).eval x * (tripleRootPoly (wpar ε t) j).eval x *
        rationalWeight (wpar ε t) K x) := by
  rw [weight_eq_DK_inv]
  funext x
  rw [div_eq_mul_inv]

/-- Each term of a transformed entry is dominated by a geometric tail (the `c₃` part) plus a
geometric series in `t` (the `c₁` part). -/
theorem tripleRoot_entry_majorant (K i j n : ℕ) :
    |Lterm ε δ c₃ c₁ t (fun x => (tripleRootPoly (wpar ε t) i).eval x *
        (tripleRootPoly (wpar ε t) j).eval x / DK ε t K x) n| ≤
      (|(c₃ : ℝ)| * ((32 / 3) * ((i : ℝ) + j + 1) ^ 2 *
        ((2 ^ i * (t ^ 2) ^ aj i) * (2 ^ j * (t ^ 2) ^ aj j)))) *
        geometricTail (t ^ 2) (max ((i + 2) / 3) ((j + 2) / 3)) n +
      (|(c₁ : ℝ)| * (2 * ((2 ^ i * (t ^ 2) ^ aj i) * (2 ^ j * (t ^ 2) ^ aj j)))) *
        t ^ (n + 1) := by
  have hq : (wpar ε t) ≠ 0 := w_ne_zero
  have hqhalf : |(wpar ε t)| ≤ 1 / 2 := by rw [abs_w]; exact (t_sq_le_half t)
  have ht0 := (t_pos t).le
  have htn : t ^ (n + 1) ≤ 1 := pow_le_one₀ ht0 (t_lt_one t).le
  rw [Lterm, entry_fun_eq, pt, opP_eq, abs_mul, abs_pow, abs_rho]
  set A := (2 ^ i * (t ^ 2) ^ aj i) * (2 ^ j * (t ^ 2) ^ aj j) with hA
  have hA0 : 0 ≤ A := by positivity
  unfold geometricTail
  split_ifs with hR
  · have hθ := tripleRoot_entry_surviving hq hqhalf K i j (n + 1) (by omega) hR
    have hv := tripleRoot_value_surviving hq hqhalf K i j (n + 1) (by omega) hR
    rw [abs_w] at hθ hv
    set θv := thetaOp (fun x => (tripleRootPoly (wpar ε t) i).eval x *
      (tripleRootPoly (wpar ε t) j).eval x * rationalWeight (wpar ε t) K x) (wpar ε t ^ (n + 1))
    set fv := (tripleRootPoly (wpar ε t) i).eval (wpar ε t ^ (n + 1)) *
      (tripleRootPoly (wpar ε t) j).eval (wpar ε t ^ (n + 1)) *
        rationalWeight (wpar ε t) K (wpar ε t ^ (n + 1))
    have htri : |(c₃ : ℝ) * θv + (c₁ : ℝ) * fv| ≤ |(c₃ : ℝ)| * |θv| + |(c₁ : ℝ)| * |fv| := by
      rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    have h3 : t ^ (n + 1) * (|(c₃ : ℝ)| * |θv|) ≤ |(c₃ : ℝ)| * |θv| := by
      have := mul_le_mul_of_nonneg_right htn (mul_nonneg (abs_nonneg (c₃ : ℝ)) (abs_nonneg θv))
      linarith
    have h3' : |(c₃ : ℝ)| * |θv| ≤ |(c₃ : ℝ)| * ((32 / 3) * ((i : ℝ) + j + 1) ^ 2 * A) *
        (t ^ 2) ^ (n + 1 - max ((i + 2) / 3) ((j + 2) / 3)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hθ (abs_nonneg _)
    have h1 : t ^ (n + 1) * (|(c₁ : ℝ)| * |fv|) ≤ |(c₁ : ℝ)| * (2 * A) * t ^ (n + 1) := by
      have := mul_le_mul_of_nonneg_left hv (mul_nonneg (pow_nonneg ht0 (n + 1))
        (abs_nonneg (c₁ : ℝ)))
      linarith
    calc t ^ (n + 1) * |(c₃ : ℝ) * θv + (c₁ : ℝ) * fv|
        ≤ t ^ (n + 1) * (|(c₃ : ℝ)| * |θv| + |(c₁ : ℝ)| * |fv|) :=
          mul_le_mul_of_nonneg_left htri (pow_nonneg ht0 _)
      _ ≤ _ := by nlinarith only [h3, h3', h1]
  · rw [tripleRoot_entry_vanish hqhalf K i j (n + 1) (by omega) (by omega),
      tripleRoot_value_vanish _ K i j (n + 1) (by omega) (by omega)]
    simp only [mul_zero, add_zero, abs_zero, zero_add]
    positivity

/-- The transformed Gram entry bound. -/
theorem tripleRoot_entry_bound (K i j : ℕ) :
    |Lfun ε δ c₃ c₁ t (fun x => (tripleRootPoly (wpar ε t) i).eval x *
        (tripleRootPoly (wpar ε t) j).eval x / DK ε t K x)| ≤
      (|(c₃ : ℝ)| + |(c₁ : ℝ)|) * ((64 / 3) * ((i : ℝ) + j + 1) ^ 2 *
        ((2 ^ i * (t ^ 2) ^ aj i) * (2 ^ j * (t ^ 2) ^ aj j))) := by
  set A := (2 ^ i * (t ^ 2) ^ aj i) * (2 ^ j * (t ^ 2) ^ aj j) with hA
  have hA0 : 0 ≤ A := by positivity
  have h := abs_tsum_le_two_parts (t_sq_pos t) (t_sq_le_half t) (t_pos t).le
    (t_le_two_thirds t) (max ((i + 2) / 3) ((j + 2) / 3))
    (summable_tripleRootGram_entry (ε := ε) (δ := δ) (c₃ := c₃) (c₁ := c₁) (t := t)
      (wpar ε t) K i j)
    (fun n => tripleRoot_entry_majorant K i j n) (by positivity) (by positivity)
  rw [Lfun_eq_tsum]
  have h4 : (4 : ℝ) ≤ (64 / 3) * ((i : ℝ) + j + 1) ^ 2 := by
    have : (1 : ℝ) ≤ ((i : ℝ) + j + 1) ^ 2 := one_le_pow₀ (by
      have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith)
    linarith
  have hc1 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (abs_nonneg (c₁ : ℝ)) hA0)
  nlinarith only [h, hc1]

/-! ### The determinant -/

theorem prod_tripleRoot_weights (r : ℝ) (K : ℕ) :
    (∏ i : Fin K, r ^ aj i.val) ^ 2 = r ^ bK K := by
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
  congr 1
  simp only [bK, Fin.sum_univ_eq_sum_range]
  omega

theorem gram_det_bound (K : ℕ) :
    |(gramR ε δ c₃ c₁ t K).det| ≤
      (K.factorial : ℝ) * ((|(c₃ : ℝ)| + |(c₁ : ℝ)|) *
        ((64 / 3) * (2 * (K : ℝ)) ^ 2 * 4 ^ K)) ^ K * (t ^ 2) ^ bK K := by
  rw [← det_tripleRootGram (ε := ε) (δ := δ) (c₃ := c₃) (c₁ := c₁) (t := t) (wpar ε t) K]
  have hM : 0 ≤ |(c₃ : ℝ)| + |(c₁ : ℝ)| := by positivity
  have hentry : ∀ i j : Fin K, |tripleRootGram ε δ c₃ c₁ t (wpar ε t) K i j| ≤
      ((|(c₃ : ℝ)| + |(c₁ : ℝ)|) * ((64 / 3) * (2 * (K : ℝ)) ^ 2 * 4 ^ K)) *
        (t ^ 2) ^ aj i.val * (t ^ 2) ^ aj j.val := by
    intro i j
    have hi : (i.val : ℝ) + 1 ≤ K := by exact_mod_cast i.isLt
    have hj : (j.val : ℝ) + 1 ≤ K := by exact_mod_cast j.isLt
    have hsq : ((i.val : ℝ) + j.val + 1) ^ 2 ≤ (2 * (K : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : (2 : ℝ) ^ i.val * 2 ^ j.val ≤ 4 ^ K := by
      rw [← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc |tripleRootGram ε δ c₃ c₁ t (wpar ε t) K i j| ≤
          (|(c₃ : ℝ)| + |(c₁ : ℝ)|) * ((64 / 3) * ((i.val : ℝ) + j.val + 1) ^ 2 *
          ((2 ^ i.val * (t ^ 2) ^ aj i.val) * (2 ^ j.val * (t ^ 2) ^ aj j.val))) :=
          tripleRoot_entry_bound K i.val j.val
      _ = (|(c₃ : ℝ)| + |(c₁ : ℝ)|) * ((64 / 3) * ((i.val : ℝ) + j.val + 1) ^ 2 *
          (2 ^ i.val * 2 ^ j.val)) * ((t ^ 2) ^ aj i.val * (t ^ 2) ^ aj j.val) := by ring
      _ ≤ (|(c₃ : ℝ)| + |(c₁ : ℝ)|) * ((64 / 3) * (2 * (K : ℝ)) ^ 2 * 4 ^ K) *
          ((t ^ 2) ^ aj i.val * (t ^ 2) ^ aj j.val) := by gcongr
      _ = _ := by ring
  have h := abs_det_le_of_scaled_entries (tripleRootGram ε δ c₃ c₁ t (wpar ε t) K)
    (fun i => (t ^ 2) ^ aj i.val) _ (fun i => pow_pos (t_sq_pos t) _) hentry
  simpa only [Fintype.card_fin, prod_tripleRoot_weights] using h

theorem prefactor_le (K : ℕ) (hK : 1 ≤ K) :
    (K.factorial : ℝ) * ((64 / 3) * (2 * (K : ℝ)) ^ 2 * 4 ^ K) ^ K ≤ (4096 : ℝ) ^ (K ^ 2) := by
  have hK2 : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hfact : (K.factorial : ℝ) ≤ 2 ^ (K ^ 2) := by
    calc (K.factorial : ℝ) ≤ (K : ℝ) ^ K := by exact_mod_cast Nat.factorial_le_pow K
      _ ≤ (2 ^ K) ^ K := pow_le_pow_left₀ (Nat.cast_nonneg _) hK2 K
      _ = 2 ^ (K ^ 2) := by rw [← pow_mul, sq]
  have hM : (64 / 3) * (2 * (K : ℝ)) ^ 2 * 4 ^ K ≤ 2 ^ (11 * K) := by
    have h1 : (2 * (K : ℝ)) ^ 2 ≤ 4 * 4 ^ K := by
      have : (K : ℝ) ^ 2 ≤ 4 ^ K := by
        calc (K : ℝ) ^ 2 ≤ (2 ^ K) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK2 2
          _ = 4 ^ K := by rw [← pow_mul, mul_comm K 2, pow_mul]; norm_num
      nlinarith
    have h4 : (4 : ℝ) ^ K = 2 ^ (2 * K) := by rw [pow_mul]; norm_num
    have h7 : (2 : ℝ) ^ 7 ≤ 2 ^ (7 * K) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (64 / 3) * (2 * (K : ℝ)) ^ 2 * 4 ^ K ≤ (64 / 3) * (4 * 4 ^ K) * 4 ^ K := by gcongr
      _ ≤ 2 ^ 7 * (2 ^ (2 * K) * 2 ^ (2 * K)) := by
          rw [h4]; nlinarith [pow_pos (two_pos (α := ℝ)) (2 * K)]
      _ ≤ 2 ^ (7 * K) * (2 ^ (2 * K) * 2 ^ (2 * K)) := by gcongr
      _ = 2 ^ (11 * K) := by rw [← pow_add, ← pow_add]; ring_nf
  have hMK : ((64 / 3) * (2 * (K : ℝ)) ^ 2 * 4 ^ K) ^ K ≤ 2 ^ (11 * K ^ 2) := by
    calc _ ≤ ((2 : ℝ) ^ (11 * K)) ^ K := pow_le_pow_left₀ (by positivity) hM K
      _ = 2 ^ (11 * K ^ 2) := by rw [← pow_mul]; ring_nf
  calc _ ≤ (2 : ℝ) ^ (K ^ 2) * 2 ^ (11 * K ^ 2) :=
        mul_le_mul hfact hMK (by positivity) (by positivity)
    _ = (4096 : ℝ) ^ (K ^ 2) := by
        rw [← pow_add, show (4096 : ℝ) = 2 ^ 12 by norm_num, ← pow_mul]; ring_nf

theorem prefactor_le_weighted (M : ℝ) (hM : 0 ≤ M) (K : ℕ) (hK : 1 ≤ K) :
    (K.factorial : ℝ) * (M * ((64 / 3) * (2 * (K : ℝ)) ^ 2 * 4 ^ K)) ^ K ≤
      (4096 * (M + 1)) ^ (K ^ 2) := by
  have h1 := prefactor_le K hK
  have hKK : K ≤ K ^ 2 := by nlinarith
  have h2 : M ^ K ≤ (M + 1) ^ (K ^ 2) :=
    (pow_le_pow_left₀ hM (by linarith) K).trans (pow_le_pow_right₀ (by linarith) hKK)
  rw [mul_pow, mul_pow (4096 : ℝ)]
  calc (K.factorial : ℝ) * (M ^ K * ((64 / 3) * (2 * (K : ℝ)) ^ 2 * 4 ^ K) ^ K)
      = M ^ K * ((K.factorial : ℝ) * ((64 / 3) * (2 * (K : ℝ)) ^ 2 * 4 ^ K) ^ K) := by ring
    _ ≤ (M + 1) ^ (K ^ 2) * (4096 : ℝ) ^ (K ^ 2) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = _ := by ring

/-- **Proposition 2′** (real decay). -/
theorem decayBound_of_fact : DecayBound ε δ c₃ c₁ t := by
  have hM : 0 ≤ |(c₃ : ℝ)| + |(c₁ : ℝ)| := by positivity
  refine ⟨4096 * (|(c₃ : ℝ)| + |(c₁ : ℝ)| + 1), by positivity, fun K hK => ?_⟩
  rw [Delta_eval_eq_det]
  calc |(gramR ε δ c₃ c₁ t K).det| ≤ (K.factorial : ℝ) * ((|(c₃ : ℝ)| + |(c₁ : ℝ)|) *
        ((64 / 3) * (2 * (K : ℝ)) ^ 2 * 4 ^ K)) ^ K * (t ^ 2) ^ bK K := gram_det_bound K
    _ ≤ (4096 * (|(c₃ : ℝ)| + |(c₁ : ℝ)| + 1)) ^ (K ^ 2) * (t ^ 2) ^ bK K :=
        mul_le_mul_of_nonneg_right (prefactor_le_weighted _ hM K hK)
          (pow_nonneg (t_sq_pos t).le _)
    _ = (4096 * (|(c₃ : ℝ)| + |(c₁ : ℝ)| + 1)) ^ (K ^ 2) * t ^ (2 * bK K) := by rw [pow_mul]

end LucasInd.Analytic
