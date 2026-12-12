module

/- Adapted from LucasInd at 56f890cf97e2e2a2e260929cf6ce8d6b90476014.
   Ported to Lean 4.36 for the odd-index Lambert argument. See LICENSE and NOTICE. -/
/-
Generalised from lean_lucasu LucasU/Analytic/Decay.lean (sign δ of ρ, operator c₃θ(θ+1)+c₁);
the pointwise half of that file, plus the value bounds for the c₁ part.
Generalised from lean_fibzeta FibZeta/Analytic/Decay.lean (ε = ±1, general t).
Adapted from uplift-universal-inc/qzeta_3-irrationality, lean/QZeta3/AnalyticEntry.lean,
lean/QZeta3/GeometricTail.lean and lean/QZeta3/AnalyticDeterminant.lean (Apache-2.0, Lean
formalisation by F. Solomon Admasu). Changes: signed nodes `w^m`, `w = εt²`, weights
`(εt)^m`, the operator `θ(θ+1) = θ² + θ`, extra factor `2^{i+j}` in the entry bound, and the
final prefactor packaged as `4096^{K²}`.
-/
public import LucasInd.Analytic.Jets

@[expose] public section

/-!
# Real decay, pointwise part (Proposition 2′)

Pointwise bounds on the terms of `L(B_iB_j/D_K)` at the node `q^m`, `q = w`.

Route (PROOF §2, PROOF_INDEP §2): `Δ_K(Ξ) = det[L(s^{i+j}/D_K)] = det[L(B_iB_j/D_K)]` (`Delta_eval_eq_det`,
`det_tripleRootGram`); the `m`-th term of `L(B_iB_j/D_K)` vanishes for `m < max(R_i,R_j)` and is
`≤ (32/3)(i+j+1)² 2^{i+j} |w|^{a_i+a_j} |w|^{m−R}` otherwise; summing,
`|L(B_iB_j/D_K)| ≤ (64/3)(i+j+1)² 2^{i+j} |w|^{a_i+a_j}`; then `Matrix.det_le` after extracting
`|w|^{a_i}` from rows and columns.  For `𝒫 = c₃θ(θ+1) + c₁` we also need the value
`B_iB_jW(q^m)` itself: it vanishes for `m < R` (`tripleRoot_value_vanish`) and is
`≤ 2·2^{i+j}|q|^{a_i+a_j}` for `m ≥ R` (`tripleRoot_value_surviving`).
-/

open Polynomial Finset Filter Topology

namespace LucasInd.Analytic

/-- Multiplication of two bounded Euler-jet triples. -/
theorem euler_product_estimate (a b u v U V A B i j t : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hu : |u| ≤ i * A * t) (hv : |v| ≤ j * B * t)
    (hU : |U| ≤ i ^ 2 * A * t) (hV : |V| ≤ j ^ 2 * B * t) :
    |a * b| ≤ A * B ∧
      |u * b + a * v| ≤ (i + j) * (A * B) * t ∧
      |U * b + 2 * u * v + a * V| ≤ (i + j) ^ 2 * (A * B) * t := by
  have hab : |a * b| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) hA
  have h₁ : |u * b + a * v| ≤ (i + j) * (A * B) * t := by
    calc _ ≤ |u * b| + |a * v| := abs_add_le _ _
      _ = |u| * |b| + |a| * |v| := by rw [abs_mul, abs_mul]
      _ ≤ (i * A * t) * B + A * (j * B * t) :=
        add_le_add (mul_le_mul hu hb (abs_nonneg _) (by positivity))
          (mul_le_mul ha hv (abs_nonneg _) hA)
      _ = _ := by ring
  have ht : t ^ 2 ≤ t := by nlinarith
  have h₂ : |U * b + 2 * u * v + a * V| ≤ (i + j) ^ 2 * (A * B) * t := by
    calc _ ≤ |U * b| + |2 * u * v| + |a * V| := abs_add_three _ _ _
      _ = |U| * |b| + 2 * |u| * |v| + |a| * |V| := by
        simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      _ ≤ (i ^ 2 * A * t) * B + 2 * (i * A * t) * (j * B * t) + A * (j ^ 2 * B * t) := by
        apply add_le_add
        · apply add_le_add (mul_le_mul hU hb (abs_nonneg _) (by positivity))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) hv
            (abs_nonneg _) (by positivity)
        · exact mul_le_mul ha hV (abs_nonneg _) hA
      _ = (i ^ 2 + j ^ 2) * (A * B) * t + (2 * i * j * A * B) * t ^ 2 := by ring
      _ ≤ (i ^ 2 + j ^ 2) * (A * B) * t + (2 * i * j * A * B) * t :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ht (by positivity))
      _ = _ := by ring
  exact ⟨hab, h₁, h₂⟩

/-- Adjoining the rational weight preserves geometric decay of a jet. -/
theorem euler_weight_estimate (a u U w v V A h x t : ℝ)
    (hA : 0 ≤ A) (hh : 0 ≤ h) (hx1 : x ≤ 1)
    (ht : x ≤ t) (ht0 : 0 ≤ t)
    (ha : |a| ≤ A) (hu : |u| ≤ h * A * t) (hU : |U| ≤ h ^ 2 * A * t)
    (hw : |w| ≤ 2) (hv : |v| ≤ (8 / 3) * x) (hV : |V| ≤ (16 / 3) * x) :
    |U * w + 2 * u * v + a * V| ≤ (16 / 3) * (h + 1) ^ 2 * A * t := by
  calc _ ≤ |U * w| + |2 * u * v| + |a * V| := abs_add_three _ _ _
    _ = |U| * |w| + 2 * |u| * |v| + |a| * |V| := by
      simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    _ ≤ (h ^ 2 * A * t) * 2 + 2 * (h * A * t) * ((8 / 3) * x) + A * ((16 / 3) * x) := by
      apply add_le_add
      · apply add_le_add (mul_le_mul hU hw (abs_nonneg _) (by positivity))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) hv
          (abs_nonneg _) (by positivity)
      · exact mul_le_mul ha hV (abs_nonneg _) hA
    _ ≤ (h ^ 2 * A * t) * 2 + (16 / 3) * (h * A * t) + (16 / 3) * A * t := by
      have h₁ := mul_le_mul_of_nonneg_left hx1 (show 0 ≤ (16 / 3) * h * A * t by positivity)
      have h₂ := mul_le_mul_of_nonneg_left ht (show 0 ≤ (16 / 3) * A by positivity)
      nlinarith only [h₁, h₂]
    _ ≤ _ := by
      have hcoeff : 2 * h ^ 2 + (16 / 3) * h + (16 / 3) ≤ (16 / 3) * (h + 1) ^ 2 := by
        nlinarith [sq_nonneg h]
      nlinarith [mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hA ht0)]

theorem contDiffAt_realPolynomial (P : ℝ[X]) (x : ℝ) : ContDiffAt ℝ 2 (fun y => P.eval y) x := by
  simp only [eval_eq_sum, Polynomial.sum_def]
  exact ContDiffAt.sum fun j _ => contDiffAt_const.mul (contDiffAt_id.pow j)

/-- Pointwise decay of a transformed entry at a surviving node `q^m`. -/
theorem tripleRoot_entry_surviving {q : ℝ} (hq : q ≠ 0) (hqhalf : |q| ≤ 1 / 2)
    (K i j m : ℕ) (hm : 1 ≤ m) (hR : max ((i + 2) / 3) ((j + 2) / 3) ≤ m) :
    |thetaOp (fun x => (tripleRootPoly q i).eval x * (tripleRootPoly q j).eval x *
        rationalWeight q K x) (q ^ m)| ≤
      (32 / 3) * ((i : ℝ) + j + 1) ^ 2 * ((2 ^ i * |q| ^ aj i) * (2 ^ j * |q| ^ aj j)) *
        |q| ^ (m - max ((i + 2) / 3) ((j + 2) / 3)) := by
  set R := max ((i + 2) / 3) ((j + 2) / 3) with hRdef
  set x := q ^ m with hxdef
  set t := |q| ^ m / |q| ^ R with htdef
  set f : ℝ → ℝ := fun x => (tripleRootPoly q i).eval x with hfdef
  set g : ℝ → ℝ := fun x => (tripleRootPoly q j).eval x with hgdef
  set A := (2 ^ i * |q| ^ aj i) * (2 ^ j * |q| ^ aj j) with hAdef
  have hq0 : 0 < |q| := abs_pos.mpr hq
  have hq1 : |q| ≤ 1 := by linarith
  have hxabs : |x| = |q| ^ m := by rw [hxdef, abs_pow]
  have hxq : |x| ≤ |q| := by rw [hxabs]; simpa only [pow_one] using pow_le_pow_of_le_one hq0.le hq1 hm
  have hx1 : |x| ≤ 1 := le_trans hxq hq1
  have hqR : 0 < |q| ^ R := pow_pos hq0 R
  have ht0 : 0 ≤ t := div_nonneg (pow_pos hq0 m).le hqR.le
  have ht1 : t ≤ 1 := (div_le_one hqR).mpr (pow_le_pow_of_le_one hq0.le hq1 hR)
  have hxt : |x| ≤ t := by
    rw [hxabs, htdef, le_div_iff₀ hqR]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (pow_le_one₀ hq0.le hq1) (pow_pos hq0 m).le
  have hi := tripleRoot_jets_common hq hq1 i m R (le_max_left _ _) hR
  have hj := tripleRoot_jets_common hq hq1 j m R (le_max_right _ _) hR
  have hf : ContDiffAt ℝ 2 f x := contDiffAt_realPolynomial (tripleRootPoly q i) x
  have hg : ContDiffAt ℝ 2 g x := contDiffAt_realPolynomial (tripleRootPoly q j) x
  have hw : ContDiffAt ℝ 2 (rationalWeight q K) x :=
    contDiffAt_rationalWeight K (factor_ne_zero hqhalf hxq K)
  have hA : 0 ≤ A := by positivity
  have hp := euler_product_estimate (f x) (g x) (theta f x) (theta g x)
    (theta (theta f) x) (theta (theta g) x) (2 ^ i * |q| ^ aj i) (2 ^ j * |q| ^ aj j) i j t
    (by positivity) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    ht0 ht1 hi.1 hj.1 hi.2.1 hj.2.1 hi.2.2 hj.2.2
  have hp0 : |(f * g) x| ≤ A := hp.1
  have hp1 : |theta (f * g) x| ≤ ((i : ℝ) + j) * A * t := by
    rw [theta_mul (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
    exact hp.2.1
  have hp2 : |theta (theta (f * g)) x| ≤ ((i : ℝ) + j) ^ 2 * A * t := by
    rw [theta_sq_mul hf hg]
    exact hp.2.2
  have hwbound := rationalWeight_euler_bounds hqhalf hxq K
  have h2 := euler_weight_estimate ((f * g) x) (theta (f * g) x)
    (theta (theta (f * g)) x) (rationalWeight q K x) (theta (rationalWeight q K) x)
    (theta (theta (rationalWeight q K)) x) A (i + j) |x| t
    hA (by positivity) hx1 hxt ht0 hp0 hp1 hp2 hwbound.1 hwbound.2.1 hwbound.2.2
  have hfg : ContDiffAt ℝ 2 (f * g) x := hf.mul hg
  have h1 : |theta ((f * g) * rationalWeight q K) x| ≤
      (16 / 3) * (((i : ℝ) + j) + 1) ^ 2 * A * t := by
    rw [theta_mul (hfg.differentiableAt (by norm_num)) (hw.differentiableAt (by norm_num))]
    have hij : (0 : ℝ) ≤ i + j := by positivity
    calc _ ≤ |theta (f * g) x| * |rationalWeight q K x| +
          |(f * g) x| * |theta (rationalWeight q K) x| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (((i : ℝ) + j) * A * t) * 2 + A * ((8 / 3) * t) := by
          apply add_le_add
          · exact mul_le_mul hp1 hwbound.1 (abs_nonneg _) (by positivity)
          · exact mul_le_mul hp0 (hwbound.2.1.trans (by linarith)) (abs_nonneg _) hA
      _ ≤ _ := by
          have hc : 2 * ((i : ℝ) + j) + 8 / 3 ≤ (16 / 3) * (((i : ℝ) + j) + 1) ^ 2 := by
            nlinarith [sq_nonneg ((i : ℝ) + j)]
          nlinarith [mul_le_mul_of_nonneg_right hc (mul_nonneg hA ht0)]
  have hfun : (fun x => (tripleRootPoly q i).eval x * (tripleRootPoly q j).eval x *
      rationalWeight q K x) = (f * g) * rationalWeight q K := rfl
  have ht : t = |q| ^ (m - R) := (pow_sub₀ |q| hq0.ne' hR).symm
  rw [hfun, thetaOp_eq_theta (f := (f * g) * rationalWeight q K) (hfg.mul hw),
    theta_sq_mul (f := f * g) (g := rationalWeight q K) hfg hw]
  calc _ ≤ |theta (theta (f * g)) x * rationalWeight q K x +
        2 * theta (f * g) x * theta (rationalWeight q K) x +
        (f * g) x * theta (theta (rationalWeight q K)) x| +
        |theta ((f * g) * rationalWeight q K) x| := abs_add_le _ _
    _ ≤ (16 / 3) * (((i : ℝ) + j) + 1) ^ 2 * A * t +
        (16 / 3) * (((i : ℝ) + j) + 1) ^ 2 * A * t := add_le_add h2 h1
    _ = _ := by rw [← ht]; ring

theorem euler_jets_mul_vanish_left {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (h₀ : f x = 0) (h₁ : theta f x = 0) (h₂ : theta (theta f) x = 0) :
    (f * g) x = 0 ∧ theta (f * g) x = 0 ∧ theta (theta (f * g)) x = 0 := by
  rw [theta_mul (f := f) (g := g) (hf.differentiableAt (by norm_num))
      (hg.differentiableAt (by norm_num)), theta_sq_mul hf hg]
  simp only [Pi.mul_apply, h₀, h₁, h₂, zero_mul, mul_zero, add_zero, and_self]

theorem euler_jets_mul_vanish_right {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (h₀ : g x = 0) (h₁ : theta g x = 0) (h₂ : theta (theta g) x = 0) :
    (f * g) x = 0 ∧ theta (f * g) x = 0 ∧ theta (theta (f * g)) x = 0 := by
  rw [mul_comm f g]
  exact euler_jets_mul_vanish_left hg hf h₀ h₁ h₂

/-- All earlier nodes contribute zero. -/
theorem tripleRoot_entry_vanish {q : ℝ} (hqhalf : |q| ≤ 1 / 2)
    (K i j m : ℕ) (hm : 1 ≤ m) (hR : m < max ((i + 2) / 3) ((j + 2) / 3)) :
    thetaOp (fun x => (tripleRootPoly q i).eval x * (tripleRootPoly q j).eval x *
      rationalWeight q K x) (q ^ m) = 0 := by
  let f : ℝ → ℝ := fun x => (tripleRootPoly q i).eval x
  let g : ℝ → ℝ := fun x => (tripleRootPoly q j).eval x
  have hf : ContDiffAt ℝ 2 f (q ^ m) := contDiffAt_realPolynomial _ _
  have hg : ContDiffAt ℝ 2 g (q ^ m) := contDiffAt_realPolynomial _ _
  have hq1 : |q| ≤ 1 := by linarith
  have hxq : |q ^ m| ≤ |q| := by
    rw [abs_pow]; simpa only [pow_one] using pow_le_pow_of_le_one (abs_nonneg q) hq1 hm
  have hw : ContDiffAt ℝ 2 (rationalWeight q K) (q ^ m) :=
    contDiffAt_rationalWeight K (factor_ne_zero hqhalf hxq K)
  have hprod : (f * g) (q ^ m) = 0 ∧ theta (f * g) (q ^ m) = 0 ∧
      theta (theta (f * g)) (q ^ m) = 0 := by
    rcases lt_max_iff.mp hR with h | h
    · obtain ⟨h₀, h₁, h₂⟩ := tripleRoot_euler_vanish q hm h
      exact euler_jets_mul_vanish_left hf hg h₀ h₁ h₂
    · obtain ⟨h₀, h₁, h₂⟩ := tripleRoot_euler_vanish q hm h
      exact euler_jets_mul_vanish_right hf hg h₀ h₁ h₂
  have hv := euler_jets_mul_vanish_left (f := f * g) (g := rationalWeight q K)
    (hf.mul hg) hw hprod.1 hprod.2.1 hprod.2.2
  have hfun : (fun x => (tripleRootPoly q i).eval x * (tripleRootPoly q j).eval x *
      rationalWeight q K x) = (f * g) * rationalWeight q K := rfl
  rw [hfun, thetaOp_eq_theta (f := (f * g) * rationalWeight q K) ((hf.mul hg).mul hw), hv.2.1,
    hv.2.2, add_zero]

/-- The value of a transformed entry at a surviving node (needed for the `c₁` part of `𝒫`). -/
theorem tripleRoot_value_surviving {q : ℝ} (hq : q ≠ 0) (hqhalf : |q| ≤ 1 / 2)
    (K i j m : ℕ) (hm : 1 ≤ m) (hR : max ((i + 2) / 3) ((j + 2) / 3) ≤ m) :
    |(tripleRootPoly q i).eval (q ^ m) * (tripleRootPoly q j).eval (q ^ m) *
        rationalWeight q K (q ^ m)| ≤
      2 * ((2 ^ i * |q| ^ aj i) * (2 ^ j * |q| ^ aj j)) := by
  have hq1 : |q| ≤ 1 := by linarith
  have hi := tripleRoot_jets_common hq hq1 i m _ (le_max_left _ _) hR
  have hj := tripleRoot_jets_common hq hq1 j m _ (le_max_right _ _) hR
  have hxq : |q ^ m| ≤ |q| := by
    rw [abs_pow]; simpa only [pow_one] using pow_le_pow_of_le_one (abs_nonneg q) hq1 hm
  have hw := rationalWeight_bound hqhalf hxq K
  rw [abs_mul, abs_mul]
  calc _ ≤ (2 ^ i * |q| ^ aj i) * (2 ^ j * |q| ^ aj j) * 2 :=
        mul_le_mul (mul_le_mul hi.1 hj.1 (abs_nonneg _) (by positivity)) hw (abs_nonneg _)
          (by positivity)
    _ = _ := by ring

/-- The value of a transformed entry vanishes at the earlier nodes. -/
theorem tripleRoot_value_vanish (q : ℝ) (K i j m : ℕ) (hm : 1 ≤ m)
    (hR : m < max ((i + 2) / 3) ((j + 2) / 3)) :
    (tripleRootPoly q i).eval (q ^ m) * (tripleRootPoly q j).eval (q ^ m) *
      rationalWeight q K (q ^ m) = 0 := by
  rcases lt_max_iff.mp hR with h | h
  · rw [(tripleRoot_euler_vanish q hm h).1]; ring
  · rw [(tripleRoot_euler_vanish q hm h).1]; ring

end LucasInd.Analytic
