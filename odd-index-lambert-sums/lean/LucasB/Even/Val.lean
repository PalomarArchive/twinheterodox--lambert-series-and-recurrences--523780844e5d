module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasInd.Denom.Nodes

@[expose] public section

/-!
# Integer valuations and the weighted order at a root of unity

* `VGe ω x k` (`k ∈ ℤ`): `v_ω(x) ≥ k`, i.e. `π^{-k} x` is regular at `ω` (`π = X − ω`).
* `Wt ω P n` for a polynomial `P` in an auxiliary variable `t` with coefficients in `RatFunc ℂ`:
  `v(P_i) ≥ n − i` for every `i`.  Applied to `P = q(z(1+t))` this is the algebraic form of the
  weighted order `wt_z(q) ≥ n` of [P] §4.1 (the coefficient of `t^i` is `q^{(i)}(z) z^i / i!`).
  No exponentials are used: `t` has weight `1`, the weight is multiplicative (`wt_mul`), lowered by
  one by `θ = s d/ds` (`wt_theta_comp`), and can be divided by a linear factor with a simple zero
  (`wt_of_mul_linear`); substituting any `t'` with `v(t') ≥ 1` gives `v ≥ n` (`vge_eval_of_wt`).
-/

open Polynomial Finset

namespace LucasB.Even

open LucasInd LucasInd.Denom

variable (c₃ c₁ : ℤ)

/-- `v_ω(x) ≥ k`. -/
def VGe (ω : ℂ) (x : RatFunc ℂ) (k : ℤ) : Prop := uniformizer ω ^ (-k) * x ∈ regularAt ω

variable {ω : ℂ}

theorem vge_zero_iff (x : RatFunc ℂ) : VGe ω x 0 ↔ x ∈ regularAt ω := by
  simp [VGe]

theorem vge_of_mem {x : RatFunc ℂ} (hx : x ∈ regularAt ω) : VGe ω x 0 := (vge_zero_iff x).2 hx

theorem mem_of_vge {x : RatFunc ℂ} (hx : VGe ω x 0) : x ∈ regularAt ω := (vge_zero_iff x).1 hx

theorem vge_zero (k : ℤ) : VGe ω 0 k := by
  simp only [VGe, mul_zero]; exact (regularAt ω).zero_mem

theorem vge_mono {x : RatFunc ℂ} {k k' : ℤ} (h : VGe ω x k) (hk : k' ≤ k) : VGe ω x k' := by
  unfold VGe at *
  have he : uniformizer ω ^ (-k') * x =
      uniformizer ω ^ ((k - k').toNat) * (uniformizer ω ^ (-k) * x) := by
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (uniformizer_ne_zero ω)]
    congr 2
    omega
  rw [he]
  exact (regularAt ω).mul_mem ((regularAt ω).pow_mem (uniformizer_mem ω) _) h

theorem vge_add {x y : RatFunc ℂ} {k : ℤ} (hx : VGe ω x k) (hy : VGe ω y k) : VGe ω (x + y) k := by
  unfold VGe at *; rw [mul_add]; exact add_mem hx hy

theorem vge_neg {x : RatFunc ℂ} {k : ℤ} (hx : VGe ω x k) : VGe ω (-x) k := by
  unfold VGe at *; rw [mul_neg]; exact neg_mem hx

theorem vge_sub {x y : RatFunc ℂ} {k : ℤ} (hx : VGe ω x k) (hy : VGe ω y k) : VGe ω (x - y) k := by
  rw [sub_eq_add_neg]; exact vge_add hx (vge_neg hy)

theorem vge_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℂ) {k : ℤ}
    (h : ∀ i ∈ s, VGe ω (f i) k) : VGe ω (∑ i ∈ s, f i) k := by
  unfold VGe at *; rw [Finset.mul_sum]; exact (regularAt ω).sum_mem h

theorem vge_mul {x y : RatFunc ℂ} {k l : ℤ} (hx : VGe ω x k) (hy : VGe ω y l) :
    VGe ω (x * y) (k + l) := by
  unfold VGe at *
  have he : uniformizer ω ^ (-(k + l)) * (x * y) =
      (uniformizer ω ^ (-k) * x) * (uniformizer ω ^ (-l) * y) := by
    rw [neg_add, zpow_add₀ (uniformizer_ne_zero ω)]; ring
  rw [he]; exact mul_mem hx hy

theorem vge_mul' {x y : RatFunc ℂ} {k l m : ℤ} (hx : VGe ω x k) (hy : VGe ω y l) (hm : m ≤ k + l) :
    VGe ω (x * y) m := vge_mono (vge_mul hx hy) hm

theorem vge_pow {x : RatFunc ℂ} {k : ℤ} (hx : VGe ω x k) (n : ℕ) : VGe ω (x ^ n) (n * k) := by
  induction n with
  | zero => simpa using vge_of_mem (regularAt ω).one_mem
  | succ n ih => rw [pow_succ]; exact vge_mul' ih hx (by push_cast; ring_nf; omega)

theorem vge_prod {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℂ) (k : ι → ℤ)
    (h : ∀ i ∈ s, VGe ω (f i) (k i)) : VGe ω (∏ i ∈ s, f i) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using vge_of_mem (regularAt ω).one_mem
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact vge_mul (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem vge_uniformizer : VGe ω (uniformizer ω) 1 := by
  unfold VGe
  rw [zpow_neg_one, inv_mul_cancel₀ (uniformizer_ne_zero ω)]
  exact (regularAt ω).one_mem

theorem vge_one_iff (x : RatFunc ℂ) : VGe ω x 1 ↔ x / uniformizer ω ∈ regularAt ω := by
  rw [VGe, zpow_neg_one, div_eq_inv_mul]

theorem vge_inv_iff (x : RatFunc ℂ) (δ : ℕ) :
    VGe ω x⁻¹ (-δ) ↔ uniformizer ω ^ δ / x ∈ regularAt ω := by
  rw [VGe, neg_neg, zpow_natCast, div_eq_mul_inv]

theorem vge_C (c : ℂ) : VGe ω (RatFunc.C c) 0 := vge_of_mem (C_mem_regularAt ω c)

theorem vge_natCast (n : ℕ) : VGe ω (n : RatFunc ℂ) 0 := vge_of_mem (natCast_mem _ n)

theorem vge_intCast (n : ℤ) : VGe ω (n : RatFunc ℂ) 0 := vge_of_mem (intCast_mem _ n)

/-- A polynomial in the base vanishing at `ω` has valuation `≥ 1`. -/
theorem vge_one_of_eval_eq_zero (f : ℂ[X]) (hf : f.eval ω = 0) :
    VGe ω (algebraMap ℂ[X] (RatFunc ℂ) f) 1 :=
  (vge_one_iff _).2 (polynomial_div_uniformizer_mem ω f hf)

/-! ### The weighted order of a polynomial in the auxiliary variable `t` -/

/-- `Wt ω P n`: `v(P_i) ≥ n − i` for all `i`. -/
def Wt (ω : ℂ) (P : (RatFunc ℂ)[X]) (n : ℤ) : Prop := ∀ i : ℕ, VGe ω (P.coeff i) (n - i)

theorem wt_mono {P : (RatFunc ℂ)[X]} {n n' : ℤ} (h : Wt ω P n) (hn : n' ≤ n) : Wt ω P n' :=
  fun i => vge_mono (h i) (by omega)

theorem wt_add {P Q : (RatFunc ℂ)[X]} {n : ℤ} (hP : Wt ω P n) (hQ : Wt ω Q n) :
    Wt ω (P + Q) n := fun i => by rw [coeff_add]; exact vge_add (hP i) (hQ i)

theorem wt_sub {P Q : (RatFunc ℂ)[X]} {n : ℤ} (hP : Wt ω P n) (hQ : Wt ω Q n) :
    Wt ω (P - Q) n := fun i => by rw [coeff_sub]; exact vge_sub (hP i) (hQ i)

theorem wt_sum {ι : Type*} (s : Finset ι) (P : ι → (RatFunc ℂ)[X]) {n : ℤ}
    (h : ∀ a ∈ s, Wt ω (P a) n) : Wt ω (∑ a ∈ s, P a) n := fun i => by
  rw [finsetSum_coeff]; exact vge_sum _ _ fun a ha => h a ha i

theorem wt_C {c : RatFunc ℂ} {k : ℤ} (h : VGe ω c k) : Wt ω (C c) k := by
  intro i
  rw [coeff_C]
  split_ifs with hi
  · subst hi; simpa using h
  · exact vge_zero _

theorem wt_one : Wt ω (1 : (RatFunc ℂ)[X]) 0 := by
  rw [← C_1]; exact wt_C (vge_of_mem (regularAt ω).one_mem)

theorem wt_X : Wt ω (X : (RatFunc ℂ)[X]) 1 := by
  intro i
  rw [coeff_X]
  split_ifs with hi
  · subst hi; simpa using vge_of_mem (regularAt ω).one_mem
  · exact vge_zero _

theorem wt_mul {P Q : (RatFunc ℂ)[X]} {n m : ℤ} (hP : Wt ω P n) (hQ : Wt ω Q m) :
    Wt ω (P * Q) (n + m) := by
  intro i
  rw [coeff_mul]
  apply vge_sum
  intro x hx
  have := mem_antidiagonal.mp hx
  exact vge_mul' (hP x.1) (hQ x.2) (by push_cast [← this]; ring_nf; omega)

theorem wt_prod {ι : Type*} (s : Finset ι) (P : ι → (RatFunc ℂ)[X]) (n : ι → ℤ)
    (h : ∀ a ∈ s, Wt ω (P a) (n a)) : Wt ω (∏ a ∈ s, P a) (∑ a ∈ s, n a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (wt_one (ω := ω))
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact wt_mul (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

/-- A linear factor `c + b t` with `v(c) ≥ δ`, `b` regular, has weight `δ` (`δ ≤ 1`). -/
theorem wt_linear {c b : RatFunc ℂ} {δ : ℤ} (hδ : δ ≤ 1) (hc : VGe ω c δ)
    (hb : b ∈ regularAt ω) : Wt ω (C c + C b * X) δ :=
  wt_add (wt_C hc) (wt_mono (by simpa using wt_mul (wt_C (vge_of_mem hb)) (wt_X (ω := ω))) hδ)

/-- Division by a linear factor `c + b t` with `π^δ / c` regular (`δ ≤ 1`, `b` regular). -/
theorem wt_of_mul_linear {Q : (RatFunc ℂ)[X]} {c b : RatFunc ℂ} {n : ℤ} {δ : ℕ} (hδ : δ ≤ 1)
    (hc : uniformizer ω ^ δ / c ∈ regularAt ω) (hc0 : c ≠ 0) (hb : b ∈ regularAt ω)
    (h : Wt ω (Q * (C c + C b * X)) (n + δ)) : Wt ω Q n := by
  have hci : VGe ω c⁻¹ (-δ) := (vge_inv_iff c δ).2 hc
  have hcoeff (i : ℕ) : (Q * (C c + C b * X)).coeff (i + 1) = Q.coeff (i + 1) * c + Q.coeff i * b := by
    rw [mul_add, coeff_add, coeff_mul_C, ← mul_assoc, coeff_mul_X, coeff_mul_C]
  have hcoeff0 : (Q * (C c + C b * X)).coeff 0 = Q.coeff 0 * c := by
    rw [mul_add, coeff_add, coeff_mul_C, ← mul_assoc, coeff_mul_X_zero, add_zero]
  intro i
  induction i with
  | zero =>
    have h0 := h 0
    rw [hcoeff0] at h0
    have : Q.coeff 0 = Q.coeff 0 * c * c⁻¹ := by field_simp
    rw [this]
    exact vge_mul' h0 hci (by push_cast; omega)
  | succ i ih =>
    have h1 := h (i + 1)
    rw [hcoeff] at h1
    have hQi : VGe ω (Q.coeff i * b) (n - i) := by simpa using vge_mul ih (vge_of_mem hb)
    have hsub : VGe ω (Q.coeff (i + 1) * c) (n + δ - (i + 1 : ℕ)) := by
      have := vge_sub h1 (vge_mono hQi (by push_cast; omega))
      simpa using this
    have : Q.coeff (i + 1) = Q.coeff (i + 1) * c * c⁻¹ := by field_simp
    rw [this]
    exact vge_mul' hsub hci (by push_cast; omega)

/-! ### Substitution and `θ` -/

/-- `T_z = z(1 + t)`: the expansion point of the weighted order at `z`. -/
noncomputable def Tsub (z : ℂ) : (RatFunc ℂ)[X] := C (RatFunc.C z) * (1 + X)

/-- `θ = s d/ds` on polynomials. -/
noncomputable def theta (q : (RatFunc ℂ)[X]) : (RatFunc ℂ)[X] := X * derivative q

theorem theta_coeff (q : (RatFunc ℂ)[X]) (k : ℕ) : (theta q).coeff k = k * q.coeff k := by
  rcases k with _ | k
  · simp [theta]
  · rw [theta, coeff_X_mul, coeff_derivative]; push_cast; ring

theorem theta_comp (z : ℂ) (q : (RatFunc ℂ)[X]) :
    (theta q).comp (Tsub z) = (1 + X) * derivative (q.comp (Tsub z)) := by
  simp only [theta, mul_comp, X_comp, derivative_comp, Tsub, derivative_mul, derivative_C,
    derivative_add, derivative_one, derivative_X, zero_mul, zero_add, mul_one]
  ring

theorem wt_derivative {P : (RatFunc ℂ)[X]} {n : ℤ} (h : Wt ω P n) : Wt ω (derivative P) (n - 1) := by
  intro i
  rw [coeff_derivative]
  exact vge_mul' (h (i + 1)) (by simpa using vge_natCast (ω := ω) (i + 1)) (by push_cast; omega)

theorem wt_theta_comp {q : (RatFunc ℂ)[X]} {z : ℂ} {n : ℤ} (h : Wt ω (q.comp (Tsub z)) n) :
    Wt ω ((theta q).comp (Tsub z)) (n - 1) := by
  rw [theta_comp]
  have h1 : Wt ω (1 + X : (RatFunc ℂ)[X]) 0 := by
    have := wt_add (wt_one (ω := ω)) (wt_mono (wt_X (ω := ω)) (show (0 : ℤ) ≤ 1 by norm_num))
    simpa using this
  simpa using wt_mul h1 (wt_derivative h)

/-- Substituting `t' ` with `v(t') ≥ 1`. -/
theorem vge_eval_of_wt {P : (RatFunc ℂ)[X]} {n : ℤ} (h : Wt ω P n) {t : RatFunc ℂ}
    (ht : VGe ω t 1) : VGe ω (P.eval t) n := by
  rw [eval_eq_sum_range]
  apply vge_sum
  intro i _
  exact vge_mul' (h i) (vge_pow ht i) (by ring_nf; omega)

theorem eval_Tsub_comp (q : (RatFunc ℂ)[X]) (z : ℂ) (t : RatFunc ℂ) :
    (q.comp (Tsub z)).eval t = q.eval (RatFunc.C z * (1 + t)) := by
  simp [Tsub, eval_comp]

end LucasB.Even
