module

/- Adapted from LucasInd at 56f890cf97e2e2a2e260929cf6ce8d6b90476014.
   Ported to Lean 4.36 for the odd-index Lambert argument. See LICENSE and NOTICE. -/
public import LucasInd.NonVan.Cauchy

@[expose] public section

-- Generalised from lean_lucasu LucasU/NonVan/Pole.lean (sign δ of ρ, operator c₃θ(θ+1)+c₁).
-- Generalised from lean_fibzeta FibZeta/NonVan/Pole.lean (ε = ±1, general t).
-- Adapted from uplift-universal-inc/qzeta_3-irrationality, lean/QZeta3/CauchyPole.lean,
-- lean/QZeta3/CauchyMeromorphic.lean and lean/QZeta3/CauchyNonrational.lean (Apache-2.0, Lean
-- formalisation by F. Solomon Admasu). Changes: Fibonacci kernel with alternating poles `w^{n+1}`;
-- summability for `|z| ≥ 1`; the rational-germ exclusion uses the positive poles `w^{2j+2}` only.

/-!
# Poles of the Cauchy transform; `𝓕` is not rational (PROOF_INDEP §5)

* `cauchyF_split` : finite head plus rescaled tail `ρ^N w^{−N} 𝓕(z/w^N)`;
* `cauchyF_local_split` : near `w^{m+1}`, `𝓕 = kern_m + (continuous)`;
* `cauchyF_cubic_pole` : `(z − w^{m+1})³ 𝓕(z) → 2c₃ρ^{m+1}w^{2(m+1)}` (`≠ 0` if `c₃ ≠ 0`);
* `cauchyF_simple_pole` : if `c₃ = 0`, `(z − w^{m+1}) 𝓕(z) → c₁ρ^{m+1}` (`≠ 0` if `c₁ ≠ 0`);
* `meromorphicOn_cauchyF_pos` : `𝓕` is meromorphic on `(0, ∞)`;
* `cauchyF_nonrational` : if `(c₃, c₁) ≠ (0, 0)`, `𝓕 Q − P` is not eventually `0` at `+∞` unless `Q = 0`.
-/

open Filter Topology Finset Polynomial

namespace LucasInd.NonVan

variable {ε δ c₃ c₁ : ℤ} {t : ℝ}

theorem abs_kern_le (hG : Good ε δ t) (n : ℕ) {z : ℝ} (hz : 1 ≤ |z|) :
    |kern ε δ c₃ c₁ t n z| ≤ (2 * |(c₃ : ℝ)| + |(c₁ : ℝ)|) * t ^ (n + 1) / (1 - t ^ 2) ^ 3 := by
  have h1 : 0 < 1 - t ^ 2 := by linarith [(tsq_lt_one hG)]
  have h11 : 1 - t ^ 2 ≤ 1 := by linarith [(tsq_pos hG)]
  set V : ℝ := (wpar ε t) ^ (n + 1) with hVdef
  have hV : |V| ≤ t ^ 2 := by
    rw [hVdef, (abs_w_pow hG)]; exact (tsq_pow_le_tsq hG) (by omega)
  have hV1 : |V| ≤ 1 := by linarith [(tsq_lt_one hG)]
  have hz0 : 0 < |z| := by linarith
  have hd : (1 - t ^ 2) * |z| ≤ |z - V| := by
    have := abs_sub_abs_le_abs_sub z V
    nlinarith [(tsq_pos hG)]
  have hd0 : 0 < (1 - t ^ 2) * |z| := mul_pos h1 hz0
  have hd1 : 1 - t ^ 2 ≤ |z - V| := by nlinarith
  have hzV : 0 < |z - V| := lt_of_lt_of_le hd0 hd
  have hz3 : |z| * (1 - t ^ 2) ^ 3 ≤ |z - V| ^ 3 := by
    have h3 := pow_le_pow_left₀ hd0.le hd 3
    have hz13 : |z| ≤ |z| ^ 3 := by
      calc |z| = |z| * 1 * 1 := by ring
        _ ≤ |z| * |z| * |z| := by gcongr
        _ = |z| ^ 3 := by ring
    calc |z| * (1 - t ^ 2) ^ 3 ≤ |z| ^ 3 * (1 - t ^ 2) ^ 3 :=
          mul_le_mul_of_nonneg_right hz13 (pow_pos h1 3).le
      _ = ((1 - t ^ 2) * |z|) ^ 3 := by ring
      _ ≤ _ := h3
  have hA : |2 * (c₃ : ℝ) * V * z / (z - V) ^ 3| ≤ 2 * |(c₃ : ℝ)| / (1 - t ^ 2) ^ 3 := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_two, abs_pow (z - V) 3]
    rw [div_le_div_iff₀ (pow_pos hzV 3) (pow_pos h1 3)]
    have hc0 : 0 ≤ 2 * |(c₃ : ℝ)| := by positivity
    have hkey : |V| * (|z| * (1 - t ^ 2) ^ 3) ≤ |z - V| ^ 3 := by
      calc |V| * (|z| * (1 - t ^ 2) ^ 3) ≤ 1 * (|z| * (1 - t ^ 2) ^ 3) :=
            mul_le_mul_of_nonneg_right hV1 (mul_nonneg (abs_nonneg _) (pow_pos h1 3).le)
        _ ≤ _ := by rw [one_mul]; exact hz3
    nlinarith [mul_le_mul_of_nonneg_left hkey hc0]
  have hB : |(c₁ : ℝ) / (z - V)| ≤ |(c₁ : ℝ)| / (1 - t ^ 2) ^ 3 := by
    rw [abs_div]
    calc |(c₁ : ℝ)| / |z - V| ≤ |(c₁ : ℝ)| / (1 - t ^ 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) h1 hd1
      _ ≤ |(c₁ : ℝ)| / (1 - t ^ 2) ^ 3 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos h1 3)
            (pow_le_of_le_one h1.le h11 (by norm_num))
  unfold kern
  rw [← hVdef, abs_mul, (abs_rho_pow hG)]
  calc t ^ (n + 1) * |2 * (c₃ : ℝ) * V * z / (z - V) ^ 3 + (c₁ : ℝ) / (z - V)|
      ≤ t ^ (n + 1) * (2 * |(c₃ : ℝ)| / (1 - t ^ 2) ^ 3 + |(c₁ : ℝ)| / (1 - t ^ 2) ^ 3) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hA hB))
          (pow_pos (t_pos hG) _).le
    _ = _ := by ring

theorem summable_kern (hG : Good ε δ t) {z : ℝ} (hz : 1 ≤ |z|) :
    Summable (fun n : ℕ => kern ε δ c₃ c₁ t n z) := by
  have hg : Summable (fun n : ℕ => (2 * |(c₃ : ℝ)| + |(c₁ : ℝ)|) * t ^ (n + 1) / (1 - t ^ 2) ^ 3) := by
    apply Summable.div_const
    apply Summable.mul_left
    exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (t_pos hG).le (t_lt_one hG))
  exact Summable.of_norm_bounded hg (fun n => by rw [Real.norm_eq_abs]; exact (abs_kern_le hG) n hz)

/-- Removing finitely many poles leaves a rescaled copy of the same transform. -/
theorem kern_shift (hG : Good ε δ t) (N n : ℕ) (z : ℝ) :
    kern ε δ c₃ c₁ t (n + N) z =
      ((δ : ℝ) * t) ^ N * ((wpar ε t) ^ N)⁻¹ * kern ε δ c₃ c₁ t n (z / (wpar ε t) ^ N) := by
  have hT : ((wpar ε t) ^ N : ℝ) ≠ 0 := (w_pow_ne_zero hG) N
  set T : ℝ := (wpar ε t) ^ N with hTdef
  have hpow : (wpar ε t) ^ (n + N + 1) = T * (wpar ε t) ^ (n + 1) := by
    rw [hTdef, ← pow_add]; congr 1; omega
  have hrho : ((δ : ℝ) * t) ^ (n + N + 1) = ((δ : ℝ) * t) ^ N * ((δ : ℝ) * t) ^ (n + 1) := by
    rw [← pow_add]; congr 1; omega
  unfold kern
  rw [hpow, hrho]
  have hminus : z - T * (wpar ε t) ^ (n + 1) = T * (z / T - (wpar ε t) ^ (n + 1)) := by
    field_simp
  rw [hminus, mul_pow]
  by_cases hza : z / T - (wpar ε t) ^ (n + 1) = 0
  · rw [hza]; simp
  field_simp

theorem cauchyF_tail_eq (hG : Good ε δ t) (N : ℕ) (z : ℝ) :
    (∑' n : ℕ, kern ε δ c₃ c₁ t (n + N) z) =
      ((δ : ℝ) * t) ^ N * ((wpar ε t) ^ N)⁻¹ * cauchyF ε δ c₃ c₁ t (z / (wpar ε t) ^ N) := by
  simp_rw [(kern_shift hG) N]
  rw [tsum_mul_left]
  rfl

/-- Exact finite head plus rescaled tail, assuming convergence of that tail. -/
theorem cauchyF_split (hG : Good ε δ t) (N : ℕ) (z : ℝ)
    (hs : Summable (fun n : ℕ => kern ε δ c₃ c₁ t n (z / (wpar ε t) ^ N))) :
    cauchyF ε δ c₃ c₁ t z = (∑ n ∈ range N, kern ε δ c₃ c₁ t n z) +
      ((δ : ℝ) * t) ^ N * ((wpar ε t) ^ N)⁻¹ * cauchyF ε δ c₃ c₁ t (z / (wpar ε t) ^ N) := by
  have htail : Summable (fun n : ℕ => kern ε δ c₃ c₁ t (n + N) z) := by
    simp only [(kern_shift hG) N]
    exact hs.mul_left _
  have hall : Summable (fun n : ℕ => kern ε δ c₃ c₁ t n z) :=
    (summable_nat_add_iff (f := fun n : ℕ => kern ε δ c₃ c₁ t n z) N).mp htail
  have heq := hall.sum_add_tsum_nat_add N
  rw [(cauchyF_tail_eq hG) N z] at heq
  exact heq.symm

theorem w_pow_injective (hG : Good ε δ t) : Function.Injective (fun m : ℕ => (wpar ε t) ^ m) := by
  intro i j hij
  have h := congrArg abs hij
  simp only [(abs_w_pow hG)] at h
  exact pow_right_injective₀ (tsq_pos hG) (ne_of_lt (tsq_lt_one hG)) h

theorem continuousAt_kern {n : ℕ} {z : ℝ} (hz : z ≠ (wpar ε t) ^ (n + 1)) :
    ContinuousAt (kern ε δ c₃ c₁ t n) z := by
  unfold kern
  have hz' : z - (wpar ε t) ^ (n + 1) ≠ 0 := sub_ne_zero.mpr hz
  exact continuousAt_const.mul
    (((continuousAt_const.mul continuousAt_id).div
      ((continuousAt_id.sub continuousAt_const).pow 3) (pow_ne_zero 3 hz')).add
      (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hz'))

/-- Near the pole `w^{m+1}`, `𝓕` is the `m`-th kernel plus a function continuous there. -/
theorem cauchyF_local_split (hG : Good ε δ t) (m : ℕ) :
    ∃ R : ℝ → ℝ, ContinuousAt R ((wpar ε t) ^ (m + 1)) ∧
      ∀ᶠ z : ℝ in 𝓝 ((wpar ε t) ^ (m + 1)),
        cauchyF ε δ c₃ c₁ t z = kern ε δ c₃ c₁ t m z + R z := by
  set r : ℝ := (wpar ε t) ^ (m + 1) with hr
  set T : ℝ := (wpar ε t) ^ (m + 2) with hT
  let s := (range (m + 2)).erase m
  have hT0 : T ≠ 0 := (w_pow_ne_zero hG) _
  have hscale : |r / T| = (t ^ 2)⁻¹ := by
    rw [abs_div, hr, hT, (abs_w_pow hG), (abs_w_pow hG), pow_succ (t ^ 2) (m + 1)]
    field_simp [(pow_pos (tsq_pos hG) (m + 1)).ne']
  have hgt : 1 < |r / T| := by
    rw [hscale]; exact one_lt_inv_iff₀.mpr ⟨(tsq_pos hG), (tsq_lt_one hG)⟩
  refine ⟨fun z => (∑ n ∈ s, kern ε δ c₃ c₁ t n z) +
    ((δ : ℝ) * t) ^ (m + 2) * T⁻¹ * cauchyF ε δ c₃ c₁ t (z / T), ?_, ?_⟩
  · have hhead : ContinuousAt (fun z => ∑ n ∈ s, kern ε δ c₃ c₁ t n z) r := by
      apply tendsto_finsetSum
      intro n hn
      have hnm : n ≠ m := (mem_erase.mp hn).1
      apply continuousAt_kern
      intro heq
      exact hnm (by have := (w_pow_injective hG) heq; omega)
    have htail : ContinuousAt
        (fun z => ((δ : ℝ) * t) ^ (m + 2) * T⁻¹ * cauchyF ε δ c₃ c₁ t (z / T)) r := by
      have hf : ContinuousAt (cauchyF ε δ c₃ c₁ t) (r / T) :=
        ((analyticAt_cauchyF_of_one_lt_abs hG) hgt).continuousAt
      exact continuousAt_const.mul
        (hf.comp (f := fun z : ℝ => z / T) (x := r) (continuousAt_id.div_const T))
    exact hhead.add htail
  · have hnear : ∀ᶠ z : ℝ in 𝓝 r, 1 < |z / T| :=
      continuousAt_const.eventually_lt
        ((continuous_abs.continuousAt).comp (f := fun z : ℝ => z / T) (continuousAt_id.div_const T))
        hgt
    filter_upwards [hnear] with z hz
    rw [(cauchyF_split hG) (m + 2) z ((summable_kern hG) hz.le)]
    rw [← Finset.sum_erase_add (range (m + 2)) (fun n => kern ε δ c₃ c₁ t n z) (a := m) (by simp)]
    dsimp [s, T]
    ring

/-- If `(z − r)^p kern_m(z) = g(z)` off `r` with `g` continuous at `r` and `p ≥ 1`, then
`(z − r)^p 𝓕(z) → g(r)`. -/
theorem cauchyF_pole_of (hG : Good ε δ t) (m p : ℕ) (hp : 1 ≤ p) (g : ℝ → ℝ)
    (hg : ContinuousAt g ((wpar ε t) ^ (m + 1)))
    (hkern : ∀ z, z ≠ (wpar ε t) ^ (m + 1) →
      (z - (wpar ε t) ^ (m + 1)) ^ p * kern ε δ c₃ c₁ t m z = g z) :
    Tendsto (fun z : ℝ => (z - (wpar ε t) ^ (m + 1)) ^ p * cauchyF ε δ c₃ c₁ t z)
      (𝓝[≠] ((wpar ε t) ^ (m + 1))) (𝓝 (g ((wpar ε t) ^ (m + 1)))) := by
  set r : ℝ := (wpar ε t) ^ (m + 1) with hr
  obtain ⟨R, hR, hsplit⟩ := cauchyF_local_split (c₃ := c₃) (c₁ := c₁) hG m
  rw [← hr] at hR hsplit
  have hlim : Tendsto (fun z : ℝ => g z + (z - r) ^ p * R z) (𝓝 r) (𝓝 (g r)) := by
    have hcont : ContinuousAt (fun z : ℝ => g z + (z - r) ^ p * R z) r :=
      hg.add (((continuousAt_id.sub continuousAt_const).pow p).mul hR)
    convert hcont.tendsto using 1
    simp [zero_pow (show p ≠ 0 by omega)]
  apply (hlim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [hsplit.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzr
  rw [hz, mul_add, hkern z hzr]

/-- Every pole `w^{m+1}` is at most cubic, with cubic coefficient `2c₃ρ^{m+1}w^{2(m+1)}`. -/
theorem cauchyF_cubic_pole (hG : Good ε δ t) (m : ℕ) :
    Tendsto (fun z : ℝ => (z - (wpar ε t) ^ (m + 1)) ^ 3 * cauchyF ε δ c₃ c₁ t z)
      (𝓝[≠] ((wpar ε t) ^ (m + 1)))
      (𝓝 (2 * (c₃ : ℝ) * ((δ : ℝ) * t) ^ (m + 1) * (wpar ε t) ^ (m + 1) * (wpar ε t) ^ (m + 1))) := by
  set r : ℝ := (wpar ε t) ^ (m + 1) with hr
  let g : ℝ → ℝ := fun z =>
    ((δ : ℝ) * t) ^ (m + 1) * (2 * (c₃ : ℝ) * r * z + (c₁ : ℝ) * (z - r) ^ 2)
  have hg : ContinuousAt g r := by
    exact continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).add
      (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow 2)))
  have h := cauchyF_pole_of (c₃ := c₃) (c₁ := c₁) hG m 3 (by norm_num) g hg (fun z hz => by
    have hz' : z - r ≠ 0 := sub_ne_zero.mpr hz
    simp only [g, kern, ← hr]
    field_simp)
  convert h using 2
  simp only [g]
  ring

/-- If `c₃ = 0`, every pole `w^{m+1}` is simple with residue `c₁ρ^{m+1}`. -/
theorem cauchyF_simple_pole (hG : Good ε δ t) (h3 : c₃ = 0) (m : ℕ) :
    Tendsto (fun z : ℝ => (z - (wpar ε t) ^ (m + 1)) ^ 1 * cauchyF ε δ c₃ c₁ t z)
      (𝓝[≠] ((wpar ε t) ^ (m + 1))) (𝓝 ((c₁ : ℝ) * ((δ : ℝ) * t) ^ (m + 1))) := by
  set r : ℝ := (wpar ε t) ^ (m + 1) with hr
  have h := cauchyF_pole_of (c₃ := c₃) (c₁ := c₁) hG m 1 le_rfl
    (fun _ => (c₁ : ℝ) * ((δ : ℝ) * t) ^ (m + 1)) continuousAt_const (fun z hz => by
    have hz' : z - r ≠ 0 := sub_ne_zero.mpr hz
    simp only [kern, ← hr, h3, Int.cast_zero, mul_zero, zero_mul, zero_div, zero_add, pow_one]
    field_simp)
  exact h

/-- At every positive point, a finite rational head and a scaled analytic tail give a
meromorphic expression for the Cauchy transform. -/
theorem meromorphicOn_cauchyF_pos (hG : Good ε δ t) :
    MeromorphicOn (cauchyF ε δ c₃ c₁ t) (Set.Ioi 0) := by
  intro z hz
  have hz0 : (0 : ℝ) < z := hz
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hz0 (tsq_lt_one hG)
  set T : ℝ := (wpar ε t) ^ N with hTdef
  have hT0 : T ≠ 0 := (w_pow_ne_zero hG) N
  have hTabs : |T| = (t ^ 2) ^ N := (abs_w_pow hG) N
  have hzt : 1 < |z / T| := by
    rw [abs_div, abs_of_pos hz0, hTabs, one_lt_div (pow_pos (tsq_pos hG) N)]; exact hN
  have hhead : MeromorphicAt (fun y : ℝ => ∑ n ∈ Finset.range N, kern ε δ c₃ c₁ t n y) z := by
    apply MeromorphicAt.fun_sum
    intro n _
    unfold kern
    exact (MeromorphicAt.const _ z).mul
      ((((MeromorphicAt.const _ z).mul (MeromorphicAt.id z)).div
        (((MeromorphicAt.id z).sub (MeromorphicAt.const _ z)).pow 3)).add
        ((MeromorphicAt.const _ z).div ((MeromorphicAt.id z).sub (MeromorphicAt.const _ z))))
  have hscale : AnalyticAt ℝ (fun y : ℝ => y / T) z := analyticAt_id.div_const
  have htail : AnalyticAt ℝ
      (fun y : ℝ => ((δ : ℝ) * t) ^ N * T⁻¹ * cauchyF ε δ c₃ c₁ t (y / T)) z :=
    analyticAt_const.mul (((analyticAt_cauchyF_of_one_lt_abs hG) hzt).comp
      (f := fun y : ℝ => y / T) hscale)
  apply (hhead.add htail.meromorphicAt).congr
  have hn : ∀ᶠ y : ℝ in 𝓝 z, 1 < |y / T| :=
    continuousAt_const.eventually_lt
      ((continuous_abs.continuousAt).comp (f := fun y : ℝ => y / T) (continuousAt_id.div_const T))
      hzt
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with y hy
  exact ((cauchyF_split hG) N y ((summable_kern hG) hy.le)).symm

/-- A meromorphic germ which vanishes at positive infinity vanishes near every positive point. -/
theorem meromorphicOn_Ioi_eventually_zero_of_atTop {f : ℝ → ℝ}
    (hf : MeromorphicOn f (Set.Ioi 0))
    (hzero : ∀ᶠ x : ℝ in atTop, f x = 0) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ y : ℝ in 𝓝[≠] x, f y = 0 := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp hzero
  let a := max A 0 + 1
  have ha : 0 < a := by dsimp [a]; linarith [le_max_right A 0]
  have hAa : A < a := by dsimp [a]; linarith [le_max_left A 0]
  have hlocal : ∀ᶠ y : ℝ in 𝓝[≠] a, f y = 0 := by
    have hn : ∀ᶠ y : ℝ in 𝓝 a, A < y := eventually_gt_nhds hAa
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with y hy
    exact hA y (le_of_lt hy)
  apply meromorphicOrderAt_eq_top_iff.mp
  exact hf.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_Ioi ha hx
    (meromorphicOrderAt_eq_top_iff.mpr hlocal)

theorem analyticAt_polynomial_eval (P : ℝ[X]) (x : ℝ) :
    AnalyticAt ℝ (fun y : ℝ => P.eval y) x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      convert hP.add hQ using 1
      ext y
      simp
  | monomial n c =>
      convert (show AnalyticAt ℝ (fun _ : ℝ => c) x from analyticAt_const).mul
        (analyticAt_id.pow n) using 1
      ext y
      simp

/-- A pole of order `p ≥ 1` with nonzero leading coefficient forces every rational denominator to
vanish at it whenever the rational identity holds in the punctured germ. -/
theorem polynomial_root_of_pole {f : ℝ → ℝ} {a c : ℝ} {p : ℕ} (hp : 1 ≤ p) (hc : c ≠ 0)
    (hpole : Tendsto (fun z : ℝ => (z - a) ^ p * f z) (𝓝[≠] a) (𝓝 c))
    (P Q : ℝ[X]) (heq : ∀ᶠ z : ℝ in 𝓝[≠] a, f z * Q.eval z - P.eval z = 0) :
    Q.eval a = 0 := by
  have hQ : Tendsto (fun z : ℝ => Q.eval z) (𝓝[≠] a) (𝓝 (Q.eval a)) :=
    (analyticAt_polynomial_eval Q a).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hP : Tendsto (fun z : ℝ => P.eval z) (𝓝[≠] a) (𝓝 (P.eval a)) :=
    (analyticAt_polynomial_eval P a).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun z : ℝ => (z - a) ^ p) (𝓝[≠] a) (𝓝 0) := by
    have h0 : Tendsto (fun z : ℝ => (z - a) ^ p) (𝓝 a) (𝓝 ((a - a) ^ p)) :=
      ((continuous_sub_right a).pow p).continuousAt.tendsto
    rw [sub_self, zero_pow (show p ≠ 0 by omega)] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun z : ℝ => (z - a) ^ p * (f z * Q.eval z - P.eval z))
      (𝓝[≠] a) (𝓝 (c * Q.eval a)) := by
    convert (hpole.mul hQ).sub (hz.mul hP) using 1
    · ext z
      ring
    · simp
  have hlim0 : Tendsto (fun z : ℝ => (z - a) ^ p * (f z * Q.eval z - P.eval z))
      (𝓝[≠] a) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [heq] with z hz
    simp [hz]
  exact (mul_eq_zero.mp (tendsto_nhds_unique hlim hlim0)).resolve_left hc

/-- Every pole `w^{m+1}` is genuine when `(c₃, c₁) ≠ (0, 0)`: triple if `c₃ ≠ 0`, simple otherwise. -/
theorem cauchyF_pole (hG : Good ε δ t) (hc : c₃ ≠ 0 ∨ c₁ ≠ 0) (m : ℕ) :
    ∃ p : ℕ, 1 ≤ p ∧ ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun z : ℝ => (z - (wpar ε t) ^ (m + 1)) ^ p * cauchyF ε δ c₃ c₁ t z)
        (𝓝[≠] ((wpar ε t) ^ (m + 1))) (𝓝 c) := by
  have hρ : (((δ : ℝ) * t) ^ (m + 1) : ℝ) ≠ 0 := pow_ne_zero _ (rho_ne_zero hG)
  by_cases h3 : c₃ = 0
  · have h1 : c₁ ≠ 0 := hc.resolve_left (not_not.mpr h3)
    refine ⟨1, le_rfl, _, mul_ne_zero (Int.cast_ne_zero.mpr h1) hρ, cauchyF_simple_pole hG h3 m⟩
  · have h2 := (w_pow_ne_zero hG) (m + 1)
    refine ⟨3, by norm_num, _, ?_, cauchyF_cubic_pole hG m⟩
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Int.cast_ne_zero.mpr h3)) hρ) h2) h2

/-- The positive poles `w^{2j+2} = t^{4j+4}`. -/
theorem w_pow_even_pos (hG : Good ε δ t) (j : ℕ) : 0 < (wpar ε t) ^ (2 * j + 2) := by
  exact Even.pow_pos ⟨j + 1, by ring⟩ (w_ne_zero hG)

/-- `𝓕` has no rational germ at `+∞` when `(c₃, c₁) ≠ (0, 0)`. -/
theorem cauchyF_nonrational (hG : Good ε δ t) (hc : c₃ ≠ 0 ∨ c₁ ≠ 0) (P Q : ℝ[X]) (hQ : Q ≠ 0) :
    ¬ ∀ᶠ x : ℝ in atTop, cauchyF ε δ c₃ c₁ t x * Q.eval x - P.eval x = 0 := by
  intro hzero
  apply hQ
  apply Q.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (f := fun j : Fin (Q.natDegree + 1) => (wpar ε t) ^ (2 * j.val + 2))
  · intro i j hij
    have := (w_pow_injective hG) hij
    apply Fin.ext
    omega
  · intro j
    have herr : MeromorphicOn (fun x => cauchyF ε δ c₃ c₁ t x * Q.eval x - P.eval x) (Set.Ioi 0) := by
      intro x hx
      exact (((meromorphicOn_cauchyF_pos hG) x hx).mul
        (analyticAt_polynomial_eval Q x).meromorphicAt).sub
        (analyticAt_polynomial_eval P x).meromorphicAt
    have heq := meromorphicOn_Ioi_eventually_zero_of_atTop herr hzero ((w_pow_even_pos hG) j.val)
    obtain ⟨p, hp, c, hc0, hpole⟩ := cauchyF_pole hG hc (2 * j.val + 1)
    exact polynomial_root_of_pole hp hc0 hpole P Q heq
  · simp

end LucasInd.NonVan
