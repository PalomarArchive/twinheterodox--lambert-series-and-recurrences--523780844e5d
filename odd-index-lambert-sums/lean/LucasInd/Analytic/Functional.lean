module

/- Adapted from LucasInd at 56f890cf97e2e2a2e260929cf6ce8d6b90476014.
   Ported to Lean 4.36 for the odd-index Lambert argument. See LICENSE and NOTICE. -/
/-
Generalised from lean_lucasu LucasU/Analytic/Functional.lean (sign δ of ρ, operator c₃θ(θ+1)+c₁).
Generalised from lean_fibzeta FibZeta/Analytic/Functional.lean (ε = ±1, general t).
Adapted from uplift-universal-inc/qzeta_3-irrationality, lean/QZeta3/Functional.lean and
lean/QZeta3/Purity.lean (Apache-2.0, Lean formalisation by F. Solomon Admasu). Changes: operator
θ² replaced by θ(θ+1) = s²∂² + 2s∂ (here c₃θ(θ+1) + c₁), positive lattice replaced by the nodes
(εt²)ⁿ with weights (δt)ⁿ, moments rewritten for `LucasInd.nu` and `LucasInd.psi`.
-/
public import LucasInd.Statements

@[expose] public section

/-!
# The real functional: calculus of `𝒫 = c₃θ(θ+1) + c₁` and the moments (PROOF_INDEP Lemma 1′)

Throughout, `[Fact (Good ε δ t)]`: `ε, δ = ±1` and `0 < t ≤ φ⁻¹`.

* `thetaOp h = θ(θ+1)h` and `opP_eq : 𝒫h = c₃ θ(θ+1)h + c₁ h`;
* `opP_add`, `opP_const_mul`, `opP_sum`, `opP_congr`: pointwise linearity of `𝒫` on functions `C²`
  at the point;
* `hasL_*`: the summed functional `∑ ρⁿ⁺¹ [𝒫h](wⁿ⁺¹)` is linear on `HasSum`s;
* `hasL_pow`: `L(s^k) = ν_k` (Lemma 1′(i));
* `hasL_simplePole`: `L(1/(1 − w^a s)) = ρ^{−a} (Ξ − S_a)` (Lemma 1′(ii)).
-/

open Polynomial Finset Filter Topology

namespace LucasInd.Analytic

/-! ### The standing hypotheses

`Good ε δ t` is split into three facts, one per variable, so that each lemma carries exactly the
hypotheses on the variables it mentions. -/

/-- A sign: `ε = ±1`. -/
def Sign (ε : ℤ) : Prop := ε = 1 ∨ ε = -1

/-- The range of `t`: `0 < t ≤ φ⁻¹`. -/
def GoodT (t : ℝ) : Prop := 0 < t ∧ t ≤ Real.goldenRatio⁻¹

theorem fact_sign_left {ε δ : ℤ} {t : ℝ} (h : Good ε δ t) : Fact (Sign ε) := ⟨h.1⟩

theorem fact_sign_right {ε δ : ℤ} {t : ℝ} (h : Good ε δ t) : Fact (Sign δ) := ⟨h.2.1⟩

theorem fact_goodT {ε δ : ℤ} {t : ℝ} (h : Good ε δ t) : Fact (GoodT t) := ⟨h.2.2⟩

variable {ε δ c₃ c₁ : ℤ} {t : ℝ} [hE : Fact (Sign ε)] [hD : Fact (Sign δ)] [hT : Fact (GoodT t)]

/-! ### Elementary facts about `t`, `ε` and `δ` -/

theorem t_pos (t : ℝ) [hT : Fact (GoodT t)] : 0 < t := hT.out.1

theorem t_lt_one (t : ℝ) [hT : Fact (GoodT t)] : t < 1 :=
  hT.out.2.trans_lt (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)

theorem t_mul_goldenRatio_le (t : ℝ) [hT : Fact (GoodT t)] :
    t * Real.goldenRatio ≤ 1 := by
  have := mul_le_mul_of_nonneg_right hT.out.2 Real.goldenRatio_pos.le
  rwa [inv_mul_cancel₀ Real.goldenRatio_ne_zero] at this

/-- `t² ≤ 1/2`, from `t ≤ φ⁻¹` and `φ² = φ + 1 ≥ 2`. -/
theorem t_sq_le_half (t : ℝ) [hT : Fact (GoodT t)] : t ^ 2 ≤ 1 / 2 := by
  have h0 := t_pos t
  have h1 := t_mul_goldenRatio_le t
  have hsq := Real.goldenRatio_sq
  have hg1 := Real.one_lt_goldenRatio
  nlinarith [mul_pos h0 (by linarith : (0 : ℝ) < Real.goldenRatio)]

/-- `t ≤ 2/3`, from `t ≤ φ⁻¹` and `φ ≥ 3/2`. -/
theorem t_le_two_thirds (t : ℝ) [hT : Fact (GoodT t)] : t ≤ 2 / 3 := by
  have h0 := t_pos t
  have h1 := t_mul_goldenRatio_le t
  have hsq := Real.goldenRatio_sq
  have hg1 := Real.one_lt_goldenRatio
  have hφ : 3 / 2 ≤ Real.goldenRatio := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hφ h0.le]

theorem eps_sq (ε : ℤ) [hE : Fact (Sign ε)] : ((ε : ℝ)) ^ 2 = 1 := by
  rcases hE.out with rfl | rfl <;> norm_num

theorem abs_eps (ε : ℤ) [hE : Fact (Sign ε)] : |(ε : ℝ)| = 1 := by
  rcases hE.out with rfl | rfl <;> norm_num

theorem delta_sq (δ : ℤ) [hD : Fact (Sign δ)] : ((δ : ℝ)) ^ 2 = 1 := by
  rcases hD.out with rfl | rfl <;> norm_num

theorem abs_delta (δ : ℤ) [hD : Fact (Sign δ)] : |(δ : ℝ)| = 1 := by
  rcases hD.out with rfl | rfl <;> norm_num

theorem t_sq_pos (t : ℝ) [Fact (GoodT t)] : 0 < t ^ 2 := pow_pos (t_pos t) 2

theorem t_sq_lt_one (t : ℝ) [Fact (GoodT t)] : t ^ 2 < 1 :=
  pow_lt_one₀ (t_pos t).le (t_lt_one t) (by norm_num)

theorem abs_w : |wpar ε t| = t ^ 2 := by
  rw [wpar, abs_mul, abs_eps ε, one_mul, abs_of_pos (t_sq_pos t)]

theorem abs_w_pow (n : ℕ) : |wpar ε t ^ n| = t ^ (2 * n) := by
  rw [abs_pow, abs_w , pow_mul]

theorem abs_rho : |(δ : ℝ) * t| = t := by
  rw [abs_mul, abs_delta δ, one_mul, abs_of_pos (t_pos t)]

theorem rho_ne_zero : (δ : ℝ) * t ≠ 0 := by
  intro h
  have := congrArg abs h
  rw [abs_rho, abs_zero] at this
  exact (t_pos t).ne' this

theorem w_ne_zero : wpar ε t ≠ 0 := by
  intro h
  have := congrArg abs h
  rw [abs_w , abs_zero] at this
  exact (t_sq_pos t).ne' this

omit hE hT in
/-- `w = ρ · (w/ρ)`, `w/ρ = εδt`. -/
theorem w_eq_rho_mul_wrho : wpar ε t = ((δ : ℝ) * t) * wrho ε δ t := by
  rw [wpar, wrho]
  push_cast
  linear_combination (-(ε : ℝ) * t ^ 2) * delta_sq δ

/-- The `n`-th node `wⁿ⁺¹ = (εt²)ⁿ⁺¹`. -/
noncomputable def pt (ε : ℤ) (t : ℝ) (n : ℕ) : ℝ := wpar ε t ^ (n + 1)

theorem abs_pt_le (n : ℕ) : |pt ε t n| ≤ t ^ 2 := by
  rw [pt, abs_w_pow , pow_mul]
  calc (t ^ 2) ^ (n + 1) ≤ (t ^ 2) ^ 1 :=
        pow_le_pow_of_le_one (t_sq_pos t).le (t_sq_lt_one t).le (by omega)
    _ = t ^ 2 := pow_one _

theorem abs_pt_lt_one (n : ℕ) : |pt ε t n| < 1 :=
  (abs_pt_le  n).trans_lt (t_sq_lt_one t)

theorem abs_w_pow_le_one (a : ℕ) : |wpar ε t ^ a| ≤ 1 := by
  rw [abs_w_pow ]; exact pow_le_one₀ (t_pos t).le (t_lt_one t).le

/-! ### The operators `θ(θ+1)` and `𝒫` -/

/-- `θ(θ+1)h = s² h'' + 2 s h'` (`θ = s d/ds`). -/
noncomputable def thetaOp (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  s ^ 2 * deriv (deriv h) s + 2 * s * deriv h s

omit hE hD hT in
theorem opP_eq (c₃ c₁ : ℤ) (h : ℝ → ℝ) (s : ℝ) :
    opP c₃ c₁ h s = (c₃ : ℝ) * thetaOp h s + (c₁ : ℝ) * h s := rfl

theorem differentiableAt_deriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (deriv f) x :=
  (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)

theorem thetaOp_congr {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    thetaOp f x = thetaOp g x := by
  simp only [thetaOp, h.deriv.deriv_eq, h.deriv_eq]

theorem thetaOp_add {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    thetaOp (fun y => f y + g y) x = thetaOp f x + thetaOp g x := by
  have he : deriv (fun y => f y + g y) =ᶠ[𝓝 x] fun y => deriv f y + deriv g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
    exact deriv_fun_add (hyf.differentiableAt (by norm_num)) (hyg.differentiableAt (by norm_num))
  simp only [thetaOp, he.deriv_eq, he.eq_of_nhds]
  rw [deriv_fun_add (differentiableAt_deriv hf) (differentiableAt_deriv hg)]
  ring

theorem thetaOp_const_mul {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    thetaOp (fun y => c * f y) x = c * thetaOp f x := by
  have he : deriv (fun y => c * f y) =ᶠ[𝓝 x] fun y => c * deriv f y := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact deriv_const_mul c (hy.differentiableAt (by norm_num))
  simp only [thetaOp, he.deriv_eq, he.eq_of_nhds]
  rw [deriv_const_mul c (differentiableAt_deriv hf)]
  ring

theorem thetaOp_zero (x : ℝ) : thetaOp (fun _ => (0 : ℝ)) x = 0 := by
  simp [thetaOp]

theorem thetaOp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {x : ℝ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    thetaOp (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, thetaOp (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using thetaOp_zero x
  | @insert i s hi ih =>
    have hfi := hf i (mem_insert_self i s)
    have hfs : ∀ j ∈ s, ContDiffAt ℝ 2 (f j) x := fun j hj => hf j (mem_insert_of_mem hj)
    simp only [sum_insert hi]
    rw [thetaOp_add hfi (ContDiffAt.sum hfs), ih hfs]

omit hE hD hT in
theorem opP_congr {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    opP c₃ c₁ f x = opP c₃ c₁ g x := by
  rw [opP_eq, opP_eq, thetaOp_congr h, h.eq_of_nhds]

omit hE hD hT in
theorem opP_add {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    opP c₃ c₁ (fun y => f y + g y) x = opP c₃ c₁ f x + opP c₃ c₁ g x := by
  simp only [opP_eq, thetaOp_add hf hg]
  ring

omit hE hD hT in
theorem opP_const_mul {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    opP c₃ c₁ (fun y => c * f y) x = c * opP c₃ c₁ f x := by
  simp only [opP_eq, thetaOp_const_mul hf c]
  ring

omit hE hD hT in
theorem opP_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {x : ℝ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    opP c₃ c₁ (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, opP c₃ c₁ (f i) x := by
  simp only [opP_eq, thetaOp_sum s f hf, sum_add_distrib, mul_sum]

/-! ### The summed functional -/

/-- The `n`-th term `ρⁿ⁺¹ [𝒫h](wⁿ⁺¹)` of `Lfun ε δ c₃ c₁ t h`. -/
noncomputable def Lterm (ε δ c₃ c₁ : ℤ) (t : ℝ) (h : ℝ → ℝ) (n : ℕ) : ℝ :=
  ((δ : ℝ) * t) ^ (n + 1) * opP c₃ c₁ h (pt ε t n)

omit hE hD hT in
theorem Lfun_eq_tsum (h : ℝ → ℝ) : Lfun ε δ c₃ c₁ t h = ∑' n, Lterm ε δ c₃ c₁ t h n := rfl

/-- `h` is `C²` on the open unit interval, which contains every node. -/
def Reg (h : ℝ → ℝ) : Prop := ∀ x : ℝ, |x| < 1 → ContDiffAt ℝ 2 h x

omit hE hD hT in
theorem hasL_congr {f g : ℝ → ℝ} {v : ℝ} (he : ∀ n, f =ᶠ[𝓝 (pt ε t n)] g)
    (hs : HasSum (Lterm ε δ c₃ c₁ t g) v) : HasSum (Lterm ε δ c₃ c₁ t f) v := by
  apply hs.congr_fun
  intro n
  simp only [Lterm, opP_congr (he n)]

omit hD in
theorem hasL_const_mul {f : ℝ → ℝ} {v : ℝ} (hf : Reg f) (hs : HasSum (Lterm ε δ c₃ c₁ t f) v)
    (c : ℝ) : HasSum (Lterm ε δ c₃ c₁ t (fun y => c * f y)) (c * v) := by
  apply (hs.mul_left c).congr_fun
  intro n
  simp only [Lterm, opP_const_mul (hf _ (abs_pt_lt_one  n)) c]
  ring

omit hD in
theorem hasL_add {f g : ℝ → ℝ} {v u : ℝ} (hf : Reg f) (hg : Reg g)
    (hs : HasSum (Lterm ε δ c₃ c₁ t f) v) (ht : HasSum (Lterm ε δ c₃ c₁ t g) u) :
    HasSum (Lterm ε δ c₃ c₁ t (fun y => f y + g y)) (v + u) := by
  apply (hs.add ht).congr_fun
  intro n
  simp only [Lterm, opP_add (hf _ (abs_pt_lt_one  n)) (hg _ (abs_pt_lt_one  n))]
  ring

omit hD in
theorem hasL_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (v : ι → ℝ)
    (hf : ∀ i ∈ s, Reg (f i)) (hs : ∀ i ∈ s, HasSum (Lterm ε δ c₃ c₁ t (f i)) (v i)) :
    HasSum (Lterm ε δ c₃ c₁ t (fun y => ∑ i ∈ s, f i y)) (∑ i ∈ s, v i) := by
  apply (hasSum_sum hs).congr_fun
  intro n
  simp only [Lterm, opP_sum s f (fun i hi => hf i hi _ (abs_pt_lt_one  n)), mul_sum]

theorem reg_add {f g : ℝ → ℝ} (hf : Reg f) (hg : Reg g) : Reg (fun y => f y + g y) :=
  fun x hx => (hf x hx).add (hg x hx)

theorem reg_const_mul {f : ℝ → ℝ} (hf : Reg f) (c : ℝ) : Reg (fun y => c * f y) :=
  fun x hx => contDiffAt_const.mul (hf x hx)

theorem reg_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Reg (f i)) :
    Reg (fun y => ∑ i ∈ s, f i y) :=
  fun x hx => ContDiffAt.sum (fun i hi => hf i hi x hx)

/-! ### Monomials (Lemma 1′(i)) -/

theorem thetaOp_pow (k : ℕ) (x : ℝ) :
    thetaOp (fun y => y ^ k) x = (k : ℝ) * (k + 1) * x ^ k := by
  have h1 : deriv (fun y : ℝ => y ^ k) = fun y => (k : ℝ) * y ^ (k - 1) := by
    funext y; exact deriv_pow_field k
  have h2 : deriv (fun y : ℝ => (k : ℝ) * y ^ (k - 1)) x =
      (k : ℝ) * (((k - 1 : ℕ) : ℝ) * x ^ (k - 1 - 1)) := by
    rw [deriv_const_mul _ (differentiableAt_pow _), deriv_pow_field]
  rw [thetaOp, h1, h2]
  rcases k with _ | _ | k
  · simp
  · norm_num
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

omit hE hD hT in
theorem opP_pow (k : ℕ) (x : ℝ) :
    opP c₃ c₁ (fun y => y ^ k) x =
      ((c₃ : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) + (c₁ : ℝ)) * x ^ k := by
  simp only [opP_eq, thetaOp_pow]
  ring

theorem reg_pow (k : ℕ) : Reg (fun y : ℝ => y ^ k) := fun _ _ => contDiffAt_id.pow k

theorem abs_alpha_lt_one (k : ℕ) : |alpha ε δ t k| < 1 := by
  rw [alpha, abs_mul, abs_rho, abs_w_pow ]
  calc t * t ^ (2 * k) ≤ t * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (t_pos t).le (t_lt_one t).le)
          (t_pos t).le
    _ < 1 := by rw [mul_one]; exact t_lt_one t

/-- `L(s^k) = ν_k`. -/
theorem hasL_pow (k : ℕ) : HasSum (Lterm ε δ c₃ c₁ t (fun y => y ^ k)) (nu ε δ c₃ c₁ t k) := by
  have hα := abs_alpha_lt_one (ε := ε) (δ := δ) (t := t) k
  have hg := ((hasSum_geometric_of_abs_lt_one hα).mul_left
    (((c₃ : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) + (c₁ : ℝ)) * alpha ε δ t k))
  have h1 : 1 - alpha ε δ t k ≠ 0 := by
    have := (abs_lt.mp hα).2; linarith
  convert hg using 1
  · funext n
    simp only [Lterm, opP_pow, pt, alpha]
    ring
  · rw [nu]; field_simp

/-- The polynomial part: `L(P) = Lpoly P`. -/
theorem hasL_poly (P : ℝ[X]) :
    HasSum (Lterm ε δ c₃ c₁ t (fun y => P.eval y)) (Lpoly ε δ c₃ c₁ t P) := by
  have he : (fun y => P.eval y) = fun y => ∑ j ∈ P.support, P.coeff j * y ^ j := by
    funext y; rw [eval_eq_sum, Polynomial.sum_def]
  rw [he, Lpoly]
  exact hasL_sum _ _ _ (fun j _ => reg_const_mul (reg_pow j) _)
    (fun j _ => hasL_const_mul (reg_pow j) (hasL_pow j) _)

theorem reg_poly (P : ℝ[X]) : Reg (fun y => P.eval y) := by
  have he : (fun y => P.eval y) = fun y => ∑ j ∈ P.support, P.coeff j * y ^ j := by
    funext y; rw [eval_eq_sum, Polynomial.sum_def]
  rw [he]
  exact reg_sum _ _ (fun j _ => reg_const_mul (reg_pow j) _)

/-! ### Simple poles (Lemma 1′(ii)) -/

theorem thetaOp_inv_affine {c x : ℝ} (hx : 1 - c * x ≠ 0) :
    thetaOp (fun y => (1 - c * y)⁻¹) x = 2 * (c * x) / (1 - c * x) ^ 3 := by
  have hd : ∀ y, 1 - c * y ≠ 0 →
      HasDerivAt (fun y => (1 - c * y)⁻¹) (c / (1 - c * y) ^ 2) y := by
    intro y hy
    have h := (((hasDerivAt_id' y).const_mul c).const_sub (1 : ℝ)).fun_inv hy
    convert h using 1
    ring
  have hn : ∀ᶠ y in 𝓝 x, 1 - c * y ≠ 0 :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually_ne hx
  have he : deriv (fun y => (1 - c * y)⁻¹) =ᶠ[𝓝 x] fun y => c / (1 - c * y) ^ 2 :=
    hn.mono fun y hy => (hd y hy).deriv
  have h2 : HasDerivAt (fun y => c / (1 - c * y) ^ 2) (2 * c ^ 2 / (1 - c * x) ^ 3) x := by
    have h := (hasDerivAt_const x c).fun_div
      ((((hasDerivAt_id' x).const_mul c).const_sub (1 : ℝ)).fun_pow 2)
      (pow_ne_zero 2 hx)
    convert h using 1
    field_simp
    ring
  rw [thetaOp, he.deriv_eq, h2.deriv, (hd x hx).deriv]
  field_simp
  ring

omit hE hD hT in
theorem opP_inv_affine {c x : ℝ} (hx : 1 - c * x ≠ 0) :
    opP c₃ c₁ (fun y => (1 - c * y)⁻¹) x =
      (c₃ : ℝ) * (2 * (c * x) / (1 - c * x) ^ 3) + (c₁ : ℝ) * (1 - c * x)⁻¹ := by
  rw [opP_eq, thetaOp_inv_affine hx]

theorem one_sub_w_pow_ne_zero {N : ℕ} (hN : 0 < N) : 1 - wpar ε t ^ N ≠ 0 := by
  have h : |wpar ε t ^ N| < 1 := by
    rw [abs_w_pow , pow_mul]
    exact pow_lt_one₀ (t_sq_pos t).le (t_sq_lt_one t) (by omega)
  have := (abs_lt.mp h).2
  linarith

/-- The constant of the bound `|ψ_N| ≤ t^N · psiC`. -/
noncomputable def psiC (c₃ c₁ : ℤ) (t : ℝ) : ℝ :=
  2 * |(c₃ : ℝ)| / (1 - t ^ 2) ^ 3 + |(c₁ : ℝ)| / (1 - t ^ 2)

theorem abs_psi_le {N : ℕ} (hN : 0 < N) : |psi ε δ c₃ c₁ t N| ≤ t ^ N * psiC c₃ c₁ t := by
  have hlow : 1 - t ^ 2 ≤ |1 - wpar ε t ^ N| := by
    have h1 : |wpar ε t ^ N| ≤ t ^ 2 := by
      rw [abs_w_pow , pow_mul]
      calc (t ^ 2) ^ N ≤ (t ^ 2) ^ 1 :=
            pow_le_pow_of_le_one (t_sq_pos t).le (t_sq_lt_one t).le (by omega)
        _ = t ^ 2 := pow_one _
    have := abs_sub_abs_le_abs_sub 1 (wpar ε t ^ N)
    rw [abs_one] at this
    linarith
  have hpos : 0 < 1 - t ^ 2 := by linarith [t_sq_lt_one t]
  have hw1 : |wpar ε t ^ N| ≤ 1 := abs_w_pow_le_one  N
  rw [psi, abs_mul, abs_pow, abs_rho]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (t_pos t).le _)
  have hA : |2 * (c₃ : ℝ) * wpar ε t ^ N / (1 - wpar ε t ^ N) ^ 3| ≤
      2 * |(c₃ : ℝ)| / (1 - t ^ 2) ^ 3 := by
    rw [abs_div, abs_mul, abs_mul, abs_two, abs_pow (1 - wpar ε t ^ N) 3]
    calc 2 * |(c₃ : ℝ)| * |wpar ε t ^ N| / |1 - wpar ε t ^ N| ^ 3
        ≤ 2 * |(c₃ : ℝ)| * 1 / |1 - wpar ε t ^ N| ^ 3 := by gcongr
      _ ≤ 2 * |(c₃ : ℝ)| * 1 / (1 - t ^ 2) ^ 3 := by gcongr
      _ = _ := by ring
  have hB : |(c₁ : ℝ) / (1 - wpar ε t ^ N)| ≤ |(c₁ : ℝ)| / (1 - t ^ 2) := by
    rw [abs_div]
    gcongr
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hA hB

theorem summable_psi : Summable (fun N : ℕ => psi ε δ c₃ c₁ t (N + 1)) := by
  have hg : Summable (fun N : ℕ => t ^ (N + 1) * psiC c₃ c₁ t) := by
    have := (summable_geometric_of_lt_one (t_pos t).le (t_lt_one t)).mul_left
      (t * psiC c₃ c₁ t)
    refine this.congr fun N => ?_
    ring
  exact Summable.of_norm_bounded hg fun N => by
    rw [Real.norm_eq_abs]; exact abs_psi_le (ε := ε) (δ := δ) (by omega)

theorem hasSum_psi :
    HasSum (fun N : ℕ => psi ε δ c₃ c₁ t (N + 1)) (XiR ε δ c₃ c₁ t) :=
  (summable_psi (ε := ε)).hasSum

omit hE hD hT in
theorem S_eq_sum_range (a : ℕ) : S ε δ c₃ c₁ t a = ∑ i ∈ range a, psi ε δ c₃ c₁ t (i + 1) := by
  induction a with
  | zero => simp [S]
  | succ a ih => rw [S, sum_Icc_succ_top (by omega), ← S, ih, sum_range_succ]

/-- `Ξ − S_a` is the tail of the series. -/
theorem hasSum_psi_tail (a : ℕ) :
    HasSum (fun n : ℕ => psi ε δ c₃ c₁ t (n + 1 + a)) (XiR ε δ c₃ c₁ t - S ε δ c₃ c₁ t a) := by
  have hs : Summable (fun n : ℕ => psi ε δ c₃ c₁ t (n + 1 + a)) := by
    have := (summable_nat_add_iff a).mpr (summable_psi (ε := ε) (δ := δ) (c₃ := c₃) (c₁ := c₁)
      (t := t))
    refine this.congr fun n => ?_
    congr 1; omega
  have h := (summable_psi (ε := ε) (δ := δ) (c₃ := c₃) (c₁ := c₁) (t := t)).sum_add_tsum_nat_add a
  have hS := S_eq_sum_range (ε := ε) (δ := δ) (c₃ := c₃) (c₁ := c₁) (t := t) a
  convert hs.hasSum using 1
  rw [hS, XiR, ← h]
  have : (fun i : ℕ => psi ε δ c₃ c₁ t (i + a + 1)) = fun n => psi ε δ c₃ c₁ t (n + 1 + a) := by
    funext n; congr 1; omega
  rw [this]
  ring

theorem reg_simplePole (c : ℝ) (hc : |c| ≤ 1) : Reg (fun y => (1 - c * y)⁻¹) := by
  intro x hx
  have : |c * x| < 1 := by
    rw [abs_mul]
    calc |c| * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right hc (abs_nonneg x)
      _ < 1 := by rw [one_mul]; exact hx
  have hne : 1 - c * x ≠ 0 := by have := (abs_lt.mp this).2; linarith
  exact (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).inv hne

/-- `L(1/(1 − w^a s)) = ρ^{−a} (Ξ − S_a)` (Lemma 1′(ii)). -/
theorem hasL_simplePole (a : ℕ) :
    HasSum (Lterm ε δ c₃ c₁ t (fun y => (1 - wpar ε t ^ a * y)⁻¹))
      ((((δ : ℝ) * t) ^ a)⁻¹ * (XiR ε δ c₃ c₁ t - S ε δ c₃ c₁ t a)) := by
  have ht0 : (δ : ℝ) * t ≠ 0 := rho_ne_zero
  convert (hasSum_psi_tail (ε := ε) (δ := δ) (c₃ := c₃) (c₁ := c₁) (t := t) a).mul_left
    ((((δ : ℝ) * t) ^ a)⁻¹) using 1
  funext n
  have hpow : wpar ε t ^ a * pt ε t n = wpar ε t ^ (n + 1 + a) := by rw [pt]; ring
  have hne : 1 - wpar ε t ^ a * pt ε t n ≠ 0 := by
    rw [hpow]; exact one_sub_w_pow_ne_zero  (by omega)
  have hne' : 1 - wpar ε t ^ (n + 1 + a) ≠ 0 := one_sub_w_pow_ne_zero  (by omega)
  simp only [Lterm]
  rw [opP_inv_affine hne, hpow, psi]
  have ha : ((δ : ℝ) * t) ^ a ≠ 0 := pow_ne_zero _ ht0
  rw [pow_add ((δ : ℝ) * t) (n + 1) a]
  generalize wpar ε t ^ (n + 1 + a) = u at hne' ⊢
  have hu3 : (1 - u) ^ 3 ≠ 0 := pow_ne_zero _ hne'
  field_simp

end LucasInd.Analytic
