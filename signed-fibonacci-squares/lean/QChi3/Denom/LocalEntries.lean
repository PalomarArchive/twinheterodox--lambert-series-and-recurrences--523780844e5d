module

public import QChi3.Denom.LocalBasis
public import QChi3.Denom.Specialize

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

/-!
# Local estimates for the entries at a root of unity

Moments, tails, residues (cluster collisions), residue sums and the periodicity of the tails
([P] §5, Lemma 5.1; paper `s6_cyclo.tex`, Lemmas `lem:local`, `lem:entries`, `lem:period`).
Adapted in part from uplift-universal's `QZeta3/CyclotomicLocal.lean` (Apache-2.0):
`uniformizer_pow_div_derivF_mem` is `uniformizer_pow_div_derivative_mem` with nodes `z^(3a)`.
The tail estimates, residue sums and periodicity are new.
-/

open Polynomial Finset
open QZeta3.Generic (regularAt uniformizer localEval localBase localEval_localBase
  uniformizer_mem uniformizer_ne_zero base_mem_regularAt inv_base_mem_regularAt
  inv_geometric_mem_regularAt uniformizer_div_geometric_mem polynomial_mem_regularAt
  inv_polynomial_mem_regularAt difference_div_uniformizer_mem inv_difference_mem_regularAt
  uniformizer_div_difference_mem polynomial_div_uniformizer_mem)

namespace QChi3.Denom

variable {𝕜 : Type*} [Field 𝕜]

/-! ### Generic facts about the indeterminate -/

theorem ratX_pow_sub_one_ne_zero {n : ℕ} (hn : 0 < n) :
    (RatFunc.X : RatFunc 𝕜) ^ n - 1 ≠ 0 := by
  have h : (RatFunc.X : RatFunc 𝕜) ^ n - 1 = algebraMap 𝕜[X] (RatFunc 𝕜) (X ^ n - 1) := by
    simp [RatFunc.algebraMap_X]
  rw [h]
  exact RatFunc.algebraMap_ne_zero (Polynomial.monic_X_pow_sub_C 1 (by omega)).ne_zero

theorem ratX_pow_injective {n m : ℕ}
    (h : (RatFunc.X : RatFunc 𝕜) ^ n = RatFunc.X ^ m) : n = m := by
  have h' : algebraMap 𝕜[X] (RatFunc 𝕜) (X ^ n) = algebraMap 𝕜[X] (RatFunc 𝕜) (X ^ m) := by
    simpa [RatFunc.algebraMap_X] using h
  have := congrArg natDegree (RatFunc.algebraMap_injective 𝕜 h')
  simpa using this

theorem ratX_ne_zero : (RatFunc.X : RatFunc 𝕜) ≠ 0 := by
  intro h
  have := ratX_pow_injective (𝕜 := 𝕜) (n := 1) (m := 2) (by rw [h]; ring)
  omega

variable [CharZero 𝕜]

theorem ratX_trin_ne_zero (j : ℕ) :
    (RatFunc.X : RatFunc 𝕜) ^ (2 * j) + RatFunc.X ^ j + 1 ≠ 0 := by
  by_cases hj : j = 0
  · subst hj; norm_num
  · intro h
    apply ratX_pow_sub_one_ne_zero (𝕜 := 𝕜) (n := 3 * j) (by omega)
    rw [show (RatFunc.X : RatFunc 𝕜) ^ (3 * j) - 1 =
      (RatFunc.X ^ j - 1) * (RatFunc.X ^ (2 * j) + RatFunc.X ^ j + 1) by ring, h, mul_zero]

/-! ### Moments -/

theorem nu_mem_of_trin (ω : 𝕜) (j : ℕ) (h : ω ^ (2 * j) + ω ^ j + 1 ≠ 0) :
    nu (RatFunc.X : RatFunc 𝕜) j ∈ regularAt ω := by
  unfold nu
  rw [div_eq_mul_inv]
  exact (regularAt ω).mul_mem ((regularAt ω).mul_mem (natCast_mem _ j)
    ((regularAt ω).pow_mem (base_mem_regularAt ω) j)) (trin_mem_regularAt ω j h)

theorem pow_three_mul_eq_one_of_trin {ω : 𝕜} {j : ℕ} (h : ω ^ (2 * j) + ω ^ j + 1 = 0) :
    ω ^ (3 * j) = 1 := by
  have : ω ^ (3 * j) - 1 = (ω ^ j - 1) * (ω ^ (2 * j) + ω ^ j + 1) := by ring
  rw [h, mul_zero] at this
  exact sub_eq_zero.mp this

/-- Case A (`3 ∤ d`): every moment is regular. -/
theorem trin_ne_zero_caseA {ω : 𝕜} {d : ℕ} (hω : IsPrimitiveRoot ω d) (hd3 : d % 3 ≠ 0)
    (j : ℕ) : ω ^ (2 * j) + ω ^ j + 1 ≠ 0 := by
  intro h
  have hdvd : d ∣ 3 * j := hω.dvd_of_pow_eq_one _ (pow_three_mul_eq_one_of_trin h)
  have hcop : Nat.Coprime d 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega
  have hj1 : ω ^ j = 1 := (hω.pow_eq_one_iff_dvd j).mpr (hcop.dvd_of_dvd_mul_left hdvd)
  rw [show 2 * j = j * 2 by ring, pow_mul, hj1] at h
  norm_num at h

/-- Case B (`d = 3e`): moments with `e ∤ j` are regular. -/
theorem trin_ne_zero_caseB {ω : 𝕜} {e : ℕ} (hω : IsPrimitiveRoot ω (3 * e)) (j : ℕ)
    (hj : ¬ e ∣ j) : ω ^ (2 * j) + ω ^ j + 1 ≠ 0 := by
  intro h
  have hdvd : 3 * e ∣ 3 * j := hω.dvd_of_pow_eq_one _ (pow_three_mul_eq_one_of_trin h)
  exact hj ((Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3)).mp hdvd)

/-- Every moment has at most a simple pole at a nonzero point. -/
theorem uniformizer_mul_nu_mem (ω : 𝕜) (hω : ω ≠ 0) (j : ℕ) :
    uniformizer ω * nu (RatFunc.X : RatFunc 𝕜) j ∈ regularAt ω := by
  by_cases hj : j = 0
  · subst hj; simp [nu]
  have hg := uniformizer_div_geometric_mem ω hω (3 * j) (by omega)
  have hne := ratX_trin_ne_zero (𝕜 := 𝕜) j
  have hne1 := ratX_pow_sub_one_ne_zero (𝕜 := 𝕜) (n := j) (by omega)
  have h := (regularAt ω).mul_mem ((regularAt ω).mul_mem ((regularAt ω).mul_mem
    (natCast_mem _ j) ((regularAt ω).pow_mem (base_mem_regularAt ω) j))
    ((regularAt ω).sub_mem ((regularAt ω).pow_mem (base_mem_regularAt ω) j)
      (regularAt ω).one_mem)) hg
  convert h using 1
  unfold nu
  rw [show (RatFunc.X : RatFunc 𝕜) ^ (3 * j) - 1 =
    (RatFunc.X ^ j - 1) * (RatFunc.X ^ (2 * j) + RatFunc.X ^ j + 1) by ring]
  field_simp

theorem Lpoly_mem_of (ω : 𝕜) (f : (RatFunc 𝕜)[X]) (hf : ∀ i, f.coeff i ∈ regularAt ω)
    (hnu : ∀ j ∈ f.support, nu (RatFunc.X : RatFunc 𝕜) j ∈ regularAt ω) :
    Lpoly RatFunc.X f ∈ regularAt ω :=
  (regularAt ω).sum_mem fun j hj => (regularAt ω).mul_mem (hf j) (hnu j hj)

/-! ### Tails -/

theorem uniformizer_sq_mul_S_mem (ω : 𝕜) (hω : ω ≠ 0) (N : ℕ) :
    uniformizer ω ^ 2 * S (RatFunc.X : RatFunc 𝕜) N ∈ regularAt ω := by
  unfold S
  rw [Finset.mul_sum]
  apply (regularAt ω).sum_mem
  intro n hn
  have hg := uniformizer_div_geometric_mem ω hω n (mem_Icc.mp hn).1
  have h := (regularAt ω).mul_mem ((regularAt ω).mul_mem (intCast_mem _ (chi n))
    ((regularAt ω).pow_mem (base_mem_regularAt ω) n)) ((regularAt ω).pow_mem hg 2)
  convert h using 1
  rw [g2_eq, div_eq_mul_inv, mul_pow]
  ring

theorem S_mem_of (ω : 𝕜) (N : ℕ) (h : ∀ n ∈ Icc 1 N, chi n ≠ 0 → ω ^ n ≠ 1) :
    S (RatFunc.X : RatFunc 𝕜) N ∈ regularAt ω := by
  unfold S
  apply (regularAt ω).sum_mem
  intro n hn
  by_cases hc : chi n = 0
  · simp [hc]
  rw [g2_eq]
  exact (regularAt ω).mul_mem (intCast_mem _ _) ((regularAt ω).mul_mem
    ((regularAt ω).pow_mem (base_mem_regularAt ω) n)
    ((regularAt ω).pow_mem (inv_geometric_mem_regularAt ω n (h n hn hc)) 2))

theorem chi_ne_zero_not_dvd {n : ℕ} (h : chi n ≠ 0) : ¬ 3 ∣ n := by
  intro h3
  apply h
  unfold chi
  have : n % 3 = 0 := by omega
  simp [this]

/-- Case A: tails `S_N` with `N < d` are regular. -/
theorem S_mem_caseA {ω : 𝕜} {d : ℕ} (hω : IsPrimitiveRoot ω d) (N : ℕ) (hN : N < d) :
    S (RatFunc.X : RatFunc 𝕜) N ∈ regularAt ω := by
  apply S_mem_of
  intro n hn _ h1
  have := Nat.le_of_dvd (mem_Icc.mp hn).1 (hω.dvd_of_pow_eq_one n h1)
  have := (mem_Icc.mp hn).2
  omega

/-- Case B: every tail is regular. -/
theorem S_mem_caseB {ω : 𝕜} {e : ℕ} (hω : IsPrimitiveRoot ω (3 * e)) (N : ℕ) :
    S (RatFunc.X : RatFunc 𝕜) N ∈ regularAt ω := by
  apply S_mem_of
  intro n _ hc h1
  exact chi_ne_zero_not_dvd hc (dvd_trans (dvd_mul_right 3 e) (hω.dvd_of_pow_eq_one n h1))

/-! ### Collisions of nodes -/

/-- Number of other nodes colliding with node `a` at `ω`. -/
noncomputable def coll (ω : 𝕜) (M a : ℕ) : ℕ := by
  classical
  exact (((Icc 1 M).erase a).filter fun b => ω ^ (3 * a) = ω ^ (3 * b)).card

theorem uniformizer_pow_div_derivF_mem (ω : 𝕜) (hω : ω ≠ 0) (M a : ℕ) (ha : a ∈ Icc 1 M) :
    uniformizer ω ^ coll ω M a /
      (derivative (F (RatFunc.X : RatFunc 𝕜) M)).eval (RatFunc.X ^ (3 * a)) ∈ regularAt ω := by
  classical
  have hprod : (∏ b ∈ (Icc 1 M).erase a,
      (if ω ^ (3 * a) = ω ^ (3 * b) then uniformizer ω else 1) /
        ((RatFunc.X : RatFunc 𝕜) ^ (3 * a) - RatFunc.X ^ (3 * b))) ∈ regularAt ω := by
    apply (regularAt ω).prod_mem
    intro b hb
    have hab : 3 * a ≠ 3 * b := by have := (mem_erase.mp hb).1; omega
    by_cases h : ω ^ (3 * a) = ω ^ (3 * b)
    · rw [ite_eq_left h]
      exact uniformizer_div_difference_mem ω hω _ _ hab
    · rw [ite_eq_right h, one_div]
      exact inv_difference_mem_regularAt ω _ _ h
  rw [Finset.prod_div_distrib] at hprod
  have hnum : (∏ b ∈ (Icc 1 M).erase a,
      if ω ^ (3 * a) = ω ^ (3 * b) then uniformizer ω else 1) = uniformizer ω ^ coll ω M a := by
    rw [← Finset.prod_filter]
    simp [coll]
  rw [hnum, ← derivative_F_eval_eq_prod RatFunc.X M a ha] at hprod
  exact hprod

theorem coll_le {ω : 𝕜} {e : ℕ} (he : 0 < e) (hη : IsPrimitiveRoot (ω ^ 3) e)
    {M c i : ℕ} (hc : c < e) (hi : i < csize M e c) :
    coll ω M (node e c i) ≤ csize M e c - 1 := by
  classical
  unfold coll
  have hsub : (((Icc 1 M).erase (node e c i)).filter
      fun b => ω ^ (3 * node e c i) = ω ^ (3 * b)) ⊆
      ((Icc 1 M).filter (fun a => a % e = (c + 1) % e)).erase (node e c i) := by
    intro b hb
    obtain ⟨hb1, hb2⟩ := mem_filter.mp hb
    obtain ⟨hb3, hb4⟩ := mem_erase.mp hb1
    refine mem_erase.mpr ⟨hb3, mem_filter.mpr ⟨hb4, ?_⟩⟩
    rw [pow_mul, pow_mul, QZeta3.Generic.primitive_pow_eq_iff_mod_eq hη he, node_mod] at hb2
    exact hb2.symm
  have hmem : node e c i ∈ (Icc 1 M).filter (fun a => a % e = (c + 1) % e) :=
    mem_filter.mpr ⟨node_mem he hc hi, node_mod⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem hmem] at h1
  have h2 := card_sameClass_le (M := M) hc
  omega

theorem uniformizer_pow_div_derivF_node_mem {ω : 𝕜} (hω : ω ≠ 0) {e : ℕ} (he : 0 < e)
    (hη : IsPrimitiveRoot (ω ^ 3) e) {M c i : ℕ} (hc : c < e) (hi : i < csize M e c) :
    uniformizer ω ^ (csize M e c - 1) /
      (derivative (F (RatFunc.X : RatFunc 𝕜) M)).eval (RatFunc.X ^ (3 * node e c i)) ∈
        regularAt ω := by
  have h := uniformizer_pow_div_derivF_mem ω hω M (node e c i) (node_mem he hc hi)
  have hle := coll_le he hη hc hi
  have hm := (regularAt ω).mul_mem ((regularAt ω).pow_mem (uniformizer_mem ω)
    (csize M e c - 1 - coll ω M (node e c i))) h
  convert hm using 1
  rw [mul_div_assoc', ← pow_add, Nat.sub_add_cancel hle]

/-! ### Basis polynomials at the nodes -/

theorem topf_eval_div_mem {ω : 𝕜} {e : ℕ} (he : 0 < e) (hη : IsPrimitiveRoot (ω ^ 3) e)
    (M c j a : ℕ) (hj : j ≤ csize M e c) (ha : a % e = (c + 1) % e) :
    (topf (RatFunc.X : RatFunc 𝕜) M e c j).eval (RatFunc.X ^ (3 * a)) / uniformizer ω ^ j ∈
      regularAt ω := by
  unfold topf
  rw [eval_prod]
  have hcard : (Ico (csize M e c - j) (csize M e c)).card = j := by
    simp only [Nat.card_Ico]; omega
  rw [show uniformizer ω ^ j = ∏ _i ∈ Ico (csize M e c - j) (csize M e c), uniformizer ω by
    rw [prod_const, hcard], ← Finset.prod_div_distrib]
  apply (regularAt ω).prod_mem
  intro i _
  simp only [eval_sub, eval_X, eval_C]
  apply difference_div_uniformizer_mem
  rw [pow_mul, pow_mul, QZeta3.Generic.primitive_pow_eq_iff_mod_eq hη he, ha, node_mod]

theorem topf_eval_top (M e c j i : ℕ) (hi : i ∈ Ico (csize M e c - j) (csize M e c)) :
    (topf (RatFunc.X : RatFunc 𝕜) M e c j).eval (RatFunc.X ^ (3 * node e c i)) = 0 := by
  unfold topf
  rw [eval_prod]
  exact prod_eq_zero hi (by simp)

theorem cplx_eval_mem (ω : 𝕜) (M e : ℕ) (c : Fin e) (a : ℕ) :
    (cplx (RatFunc.X : RatFunc 𝕜) M e c).eval (RatFunc.X ^ (3 * a)) ∈ regularAt ω := by
  unfold cplx clusterProd
  rw [eval_prod]
  apply (regularAt ω).prod_mem
  intro c' _
  rw [eval_prod]
  apply (regularAt ω).prod_mem
  intro i _
  simp only [eval_sub, eval_X, eval_C]
  exact (regularAt ω).sub_mem ((regularAt ω).pow_mem (base_mem_regularAt ω) _)
    ((regularAt ω).pow_mem (base_mem_regularAt ω) _)

theorem cplx_eval_node_ne (M e : ℕ) (c c' : Fin e) (hcc : c' ≠ c) (i : ℕ)
    (hi : i < csize M e c') :
    (cplx (RatFunc.X : RatFunc 𝕜) M e c).eval (RatFunc.X ^ (3 * node e c' i)) = 0 := by
  unfold cplx
  rw [eval_prod]
  apply prod_eq_zero (mem_erase.mpr ⟨hcc, mem_univ _⟩)
  unfold clusterProd
  rw [eval_prod]
  exact prod_eq_zero (mem_range.mpr hi) (by simp)

theorem Fp_eval_node (M e : ℕ) (c : Fin e) (i : ℕ) (hi : i < csize M e c) :
    (Fp (RatFunc.X : RatFunc 𝕜) M e).eval (RatFunc.X ^ (3 * node e c i)) = 0 := by
  unfold Fp
  rw [eval_prod]
  apply prod_eq_zero (mem_univ c)
  unfold clusterProd
  rw [eval_prod]
  exact prod_eq_zero (mem_range.mpr hi) (by simp)

/-- Numerator of a residue: `f(r_a)/u^{j+k}` is regular for `f = N_{c,j} N_{c,k}`, `a ∈ I_c`. -/
theorem residue_num_mem {ω : 𝕜} {e : ℕ} (he : 0 < e)
    (hη : IsPrimitiveRoot (ω ^ 3) e) (M : ℕ) (c : Fin e) {j k : ℕ}
    (hj : j ≤ csize M e c) (hk : k ≤ csize M e c) (a : ℕ) (ha : a % e = (c.val + 1) % e) :
    (cplx (RatFunc.X : RatFunc 𝕜) M e c * topf RatFunc.X M e c j *
        (cplx RatFunc.X M e c * topf RatFunc.X M e c k)).eval (RatFunc.X ^ (3 * a)) /
      uniformizer ω ^ (j + k) ∈ regularAt ω := by
  have hA (l : ℕ) (hl : l ≤ csize M e c) :
      (cplx (RatFunc.X : RatFunc 𝕜) M e c * topf RatFunc.X M e c l).eval
        (RatFunc.X ^ (3 * a)) / uniformizer ω ^ l ∈ regularAt ω := by
    rw [eval_mul, mul_div_assoc]
    exact (regularAt ω).mul_mem (cplx_eval_mem ω M e c a)
      (topf_eval_div_mem he hη M c l a hl ha)
  have hN := QZeta3.Generic.product_div_uniformizer_pow_mem ω _ _ j k (hA j hj) (hA k hk)
  rwa [← eval_mul] at hN

/-- Denominator of a residue: `u^{m−1}/(r_a F'(r_a))` is regular for `a ∈ I_c`. -/
theorem residue_den_mem {ω : 𝕜} (hω : ω ≠ 0) {e : ℕ} (he : 0 < e)
    (hη : IsPrimitiveRoot (ω ^ 3) e) (M : ℕ) (c : Fin e) {i : ℕ} (hi : i < csize M e c) :
    uniformizer ω ^ (csize M e c - 1) / ((RatFunc.X : RatFunc 𝕜) ^ (3 * node e c i) *
      (derivative (F (RatFunc.X : RatFunc 𝕜) M)).eval (RatFunc.X ^ (3 * node e c i))) ∈
        regularAt ω := by
  have h := (regularAt ω).mul_mem ((regularAt ω).pow_mem (inv_base_mem_regularAt ω hω)
    (3 * node e c i)) (uniformizer_pow_div_derivF_node_mem hω he hη c.isLt hi)
  convert h using 1
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_pow]
  ring

/-- The basic residue estimate: for `f = N_{c,j} N_{c,k}` and a node `a` of the cluster `c`,
`u^w · f(r_a)/(r_a F'(r_a)) · q` is regular when `u^s q` is regular and
`m − 1 + s ≤ w + j + k`. -/
theorem residue_term_mem {ω : 𝕜} (hω : ω ≠ 0) {e : ℕ} (he : 0 < e)
    (hη : IsPrimitiveRoot (ω ^ 3) e) (M : ℕ) (c : Fin e) {j k i : ℕ}
    (hj : j < csize M e c) (hk : k < csize M e c) (hi : i < csize M e c)
    (q : RatFunc 𝕜) (s w : ℕ) (hq : uniformizer ω ^ s * q ∈ regularAt ω)
    (hw : csize M e c - 1 + s ≤ w + (j + k)) :
    uniformizer ω ^ w *
      ((cplx (RatFunc.X : RatFunc 𝕜) M e c * topf RatFunc.X M e c j *
        (cplx RatFunc.X M e c * topf RatFunc.X M e c k)).eval (RatFunc.X ^ (3 * node e c i)) /
        (RatFunc.X ^ (3 * node e c i) *
          (derivative (F (RatFunc.X : RatFunc 𝕜) M)).eval (RatFunc.X ^ (3 * node e c i)))) * q ∈
      regularAt ω :=
  QZeta3.Generic.scaled_ratio_mul_mem ω _ _ q (j + k) (csize M e c - 1) s w
    (residue_num_mem (ω := ω) he hη M c hj.le hk.le (node e c i) node_mod)
    (residue_den_mem hω he hη M c hi) hq hw

/-- Variant for a factor `q` with a zero: `u^w · f(r_a)/(r_a F'(r_a)) · q` is regular when
`q/u` is regular and `m − 1 ≤ w + j + k + 1`. -/
theorem residue_term_mem_of_zero {ω : 𝕜} (hω : ω ≠ 0) {e : ℕ} (he : 0 < e)
    (hη : IsPrimitiveRoot (ω ^ 3) e) (M : ℕ) (c : Fin e) {j k i : ℕ}
    (hj : j < csize M e c) (hk : k < csize M e c) (hi : i < csize M e c)
    (q : RatFunc 𝕜) (w : ℕ) (hq : q / uniformizer ω ^ 1 ∈ regularAt ω)
    (hw : csize M e c - 1 ≤ w + (j + k + 1)) :
    uniformizer ω ^ w *
      ((cplx (RatFunc.X : RatFunc 𝕜) M e c * topf RatFunc.X M e c j *
        (cplx RatFunc.X M e c * topf RatFunc.X M e c k)).eval (RatFunc.X ^ (3 * node e c i)) /
        (RatFunc.X ^ (3 * node e c i) *
          (derivative (F (RatFunc.X : RatFunc 𝕜) M)).eval (RatFunc.X ^ (3 * node e c i)))) * q ∈
      regularAt ω := by
  have hN1 := residue_num_mem (ω := ω) he hη M c hj.le hk.le (node e c i) node_mod
  have hN := QZeta3.Generic.product_div_uniformizer_pow_mem ω _ q (j + k) 1 hN1 hq
  have h := QZeta3.Generic.scaled_ratio_mem ω _ _ (j + k + 1) (csize M e c - 1) w hN
    (residue_den_mem hω he hη M c hi) hw
  convert h using 1
  ring

/-- A linear polynomial `C ρ · (X − C S)` is cleared coefficientwise. -/
theorem linear_term_coeff_mem (ω : 𝕜) (w : ℕ) (ρ T : RatFunc 𝕜)
    (h1 : uniformizer ω ^ w * ρ * 1 ∈ regularAt ω) (h0 : uniformizer ω ^ w * ρ * T ∈ regularAt ω)
    (i : ℕ) : uniformizer ω ^ w * (C ρ * (X - C T)).coeff i ∈ regularAt ω := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub]
  by_cases hi0 : i = 0
  · subst i
    simp only [Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub, mul_neg]
    simpa [mul_assoc] using (regularAt ω).neg_mem h0
  · by_cases hi1 : i = 1
    · subst i
      simpa [mul_assoc] using h1
    · simp [Polynomial.coeff_X, Polynomial.coeff_C, hi0, Ne.symm hi1]

/-! ### Residue sums -/

theorem residue_sum_eq (M : ℕ) (f : (RatFunc 𝕜)[X]) :
    ∑ a ∈ Icc 1 M, f.eval ((RatFunc.X : RatFunc 𝕜) ^ (3 * a)) /
      (derivative (F (RatFunc.X : RatFunc 𝕜) M)).eval (RatFunc.X ^ (3 * a)) =
      (f %ₘ F RatFunc.X M).coeff (M - 1) := by
  have hinj : Set.InjOn (fun a : ℕ => (RatFunc.X : RatFunc 𝕜) ^ (3 * a)) (Icc 1 M : Set ℕ) := by
    intro a _ b _ h
    have := ratX_pow_injective (𝕜 := 𝕜) h
    omega
  have hcard : (Icc 1 M).card = M := by simp
  have hdeg : (f %ₘ F RatFunc.X M).degree < (Icc 1 M).card := by
    have h := Polynomial.degree_modByMonic_lt f (F_monic (RatFunc.X : RatFunc 𝕜) M)
    rw [Polynomial.degree_eq_natDegree (F_monic _ M).ne_zero, F_natDegree] at h
    rw [hcard]
    exact h
  have h := Lagrange.coeff_eq_sum hinj hdeg
  rw [hcard] at h
  rw [h]
  apply sum_congr rfl
  intro a ha
  have hroot : (F (RatFunc.X : RatFunc 𝕜) M).eval (RatFunc.X ^ (3 * a)) = 0 := by
    unfold F
    rw [eval_prod]
    exact prod_eq_zero ha (by simp)
  rw [derivative_F_eval_eq_prod RatFunc.X M a ha]
  congr 1
  exact (Polynomial.eval₂_modByMonic_eq_self_of_root hroot).symm

theorem residue_sum_mem (ω : 𝕜) (M : ℕ) (f : (RatFunc 𝕜)[X])
    (hf : ∀ i, f.coeff i ∈ regularAt ω) :
    ∑ a ∈ Icc 1 M, f.eval ((RatFunc.X : RatFunc 𝕜) ^ (3 * a)) /
      (derivative (F (RatFunc.X : RatFunc 𝕜) M)).eval (RatFunc.X ^ (3 * a)) ∈ regularAt ω := by
  rw [residue_sum_eq]
  exact remainder_coeff_mem_subring _ _ (base_mem_regularAt ω) M f hf _

/-! ### Periodicity of the tails (Lemma 5.1) -/

theorem div_uniformizer_mem_of_eval_zero (ω : 𝕜) (x : RatFunc 𝕜) (hx : x ∈ regularAt ω)
    (h0 : localEval ω ⟨x, hx⟩ = 0) : x / uniformizer ω ∈ regularAt ω := by
  have hx' := hx
  obtain ⟨f, g, hg, hxe⟩ := hx'
  have hg0 : algebraMap 𝕜[X] (RatFunc 𝕜) g ≠ 0 := by
    apply RatFunc.algebraMap_ne_zero
    intro h; exact hg (by rw [h, eval_zero])
  have hmul : (⟨x, hx⟩ : regularAt ω) * ⟨algebraMap 𝕜[X] (RatFunc 𝕜) g,
      polynomial_mem_regularAt ω g⟩ = ⟨algebraMap 𝕜[X] (RatFunc 𝕜) f,
      polynomial_mem_regularAt ω f⟩ := by
    apply Subtype.ext
    simp only [Subring.coe_mul]
    rw [hxe, div_mul_cancel₀ _ hg0]
  have hev := congrArg (localEval ω) hmul
  rw [map_mul, h0, zero_mul, QZeta3.Generic.localEval_polynomial] at hev
  have hf0 : f.eval ω = 0 := hev.symm
  have h1 := polynomial_div_uniformizer_mem ω f hf0
  have h2 := inv_polynomial_mem_regularAt ω g hg
  have h := (regularAt ω).mul_mem h1 h2
  convert h using 1
  rw [hxe]
  field_simp

theorem chi_sub (d n : ℕ) (hd : d % 3 = 0) (hn : n ≤ d) : chi (d - n) = - chi n := by
  unfold chi
  split_ifs <;> omega

theorem chi_add (d n : ℕ) (hd : d % 3 = 0) : chi (n + d) = chi n := by
  unfold chi
  have : (n + d) % 3 = n % 3 := by omega
  rw [this]

theorem g2_inv (y : 𝕜) (hy : y ≠ 0) : g2 y⁻¹ = g2 y := by
  unfold g2
  by_cases hy1 : y = 1
  · subst hy1; simp
  · have h1 : (1 : 𝕜) - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
    have h2 : (1 : 𝕜) - y⁻¹ ≠ 0 := by
      rw [sub_ne_zero]; intro h; apply hy1; rw [eq_comm, inv_eq_one] at h; exact h
    field_simp
    ring

/-- The summand `χ(n) g(ω^n)` of a tail at `ω`. -/
def tailTerm (ω : 𝕜) (n : ℕ) : 𝕜 := (chi n : 𝕜) * g2 (ω ^ n)

theorem tailTerm_block_zero {ω : 𝕜} {d : ℕ} (hω : IsPrimitiveRoot ω d) (hd3 : d % 3 = 0)
    (hd : 0 < d) : ∑ n ∈ range d, tailTerm ω n = 0 := by
  have hω0 : ω ≠ 0 := (hω.isUnit (by omega)).ne_zero
  have hneg (n : ℕ) (h1 : 0 < n) (h2 : n < d) : tailTerm ω n + tailTerm ω (d - n) = 0 := by
    unfold tailTerm
    rw [chi_sub d n hd3 h2.le]
    have hinv : ω ^ (d - n) = (ω ^ n)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, Nat.sub_add_cancel h2.le, hω.pow_eq_one]
    rw [hinv, g2_inv _ (pow_ne_zero _ hω0)]
    push_cast
    ring
  have h0 : tailTerm ω 0 = 0 := by simp [tailTerm, chi]
  apply Finset.sum_involution (fun n _ => if n = 0 then 0 else d - n)
  · intro n hn
    by_cases h : n = 0
    · subst h; simp [h0]
    · rw [ite_eq_right h]
      exact hneg n (by omega) (mem_range.mp hn)
  · intro n hn hne
    by_cases h : n = 0
    · subst h; exact absurd h0 hne
    · rw [ite_eq_right h]
      intro heq
      have hn' := mem_range.mp hn
      have h2 := hneg n (by omega) hn'
      rw [heq] at h2
      apply hne
      have : (2 : 𝕜) * tailTerm ω n = 0 := by linear_combination h2
      simpa using this
  · intro n hn
    have := mem_range.mp hn
    split_ifs <;> exact mem_range.mpr (by omega)
  · intro n hn
    have := mem_range.mp hn
    split_ifs with h1 h2 <;> omega

theorem tailTerm_periodic {ω : 𝕜} {d : ℕ} (hω : IsPrimitiveRoot ω d) (hd3 : d % 3 = 0)
    (n : ℕ) : tailTerm ω (n + d) = tailTerm ω n := by
  unfold tailTerm
  rw [chi_add d n hd3, pow_add, hω.pow_eq_one, mul_one]

theorem tailTerm_shift {ω : 𝕜} {d : ℕ} (hω : IsPrimitiveRoot ω d) (hd3 : d % 3 = 0)
    (N : ℕ) : ∑ i ∈ range d, tailTerm ω (N + i) = ∑ i ∈ range d, tailTerm ω i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun i => tailTerm ω (N + i)) d
    have h2 := Finset.sum_range_succ' (fun i => tailTerm ω (N + i)) d
    have h3 : tailTerm ω (N + d) = tailTerm ω (N + 0) := by
      rw [add_zero, tailTerm_periodic hω hd3]
    have h4 : ∑ i ∈ range d, tailTerm ω (N + (i + 1)) = ∑ i ∈ range d, tailTerm ω (N + 1 + i) := by
      apply sum_congr rfl; intro i _; congr 1; ring
    rw [← h4]
    linear_combination h1 - h2 + h3

theorem tailTerm_sum_blocks {ω : 𝕜} {d : ℕ} (hω : IsPrimitiveRoot ω d) (hd3 : d % 3 = 0)
    (hd : 0 < d) (A t : ℕ) : ∑ n ∈ Ioc A (A + d * t), tailTerm ω n = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Finset.sum_Ioc_consecutive _ (show A ≤ A + d * t by omega)
      (show A + d * t ≤ A + d * (t + 1) by nlinarith), ih, zero_add]
    have : Ioc (A + d * t) (A + d * (t + 1)) = Ico (A + d * t + 1) (A + d * t + 1 + d) := by
      ext n; simp only [mem_Ioc, mem_Ico]; constructor <;> intro h <;> constructor <;>
        nlinarith [h.1, h.2]
    rw [this, Finset.sum_Ico_eq_sum_range, show A + d * t + 1 + d - (A + d * t + 1) = d by omega,
      tailTerm_shift hω hd3, tailTerm_block_zero hω hd3 hd]

/-- The tail summand as an element of the local ring. -/
noncomputable def tailElem (ω : 𝕜) (n : ℕ) : regularAt ω := by
  classical
  exact if h : ω ^ n = 1 then 0 else
    (chi n : regularAt ω) * (localBase ω) ^ n *
      (⟨((RatFunc.X : RatFunc 𝕜) ^ n - 1)⁻¹, inv_geometric_mem_regularAt ω n h⟩) ^ 2

theorem tailElem_coe {ω : 𝕜} (n : ℕ) (h : chi n ≠ 0 → ω ^ n ≠ 1) :
    ((tailElem ω n : regularAt ω) : RatFunc 𝕜) = (chi n : RatFunc 𝕜) * g2 (RatFunc.X ^ n) := by
  unfold tailElem
  split_ifs with h1
  · have : chi n = 0 := by by_contra hc; exact h hc h1
    simp [this]
  · simp [g2_eq, localBase, mul_assoc]

theorem tailElem_eval {ω : 𝕜} (n : ℕ) (h : chi n ≠ 0 → ω ^ n ≠ 1) :
    localEval ω (tailElem ω n) = tailTerm ω n := by
  unfold tailElem tailTerm
  split_ifs with h1
  · have : chi n = 0 := by by_contra hc; exact h hc h1
    simp [this]
  · have hinv : localEval ω (⟨((RatFunc.X : RatFunc 𝕜) ^ n - 1)⁻¹,
        inv_geometric_mem_regularAt ω n h1⟩ : regularAt ω) = (ω ^ n - 1)⁻¹ := by
      have hprod : ((localBase ω) ^ n - 1) * (⟨((RatFunc.X : RatFunc 𝕜) ^ n - 1)⁻¹,
          inv_geometric_mem_regularAt ω n h1⟩ : regularAt ω) = 1 := by
        apply Subtype.ext
        simp only [localBase]
        push_cast
        exact mul_inv_cancel₀ (ratX_pow_sub_one_ne_zero (by
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · subst h0; simp at h1
          · exact h0))
      have h2 := congrArg (localEval ω) hprod
      rw [map_mul, map_one, map_sub, map_pow, localEval_localBase, map_one] at h2
      exact eq_inv_of_mul_eq_one_right h2
    rw [map_mul, map_mul, map_pow, map_pow, hinv, localEval_localBase, map_intCast, g2_eq]
    ring

/-- Lemma 5.1: if `d = 3e` and `a ≡ a' (mod e)`, then `S_{3a'} − S_{3a}` vanishes at `ω`. -/
theorem S_diff_div_mem {ω : 𝕜} {e : ℕ} (hω : IsPrimitiveRoot ω (3 * e)) (he : 0 < e)
    (a t : ℕ) :
    (S (RatFunc.X : RatFunc 𝕜) (3 * (a + e * t)) - S RatFunc.X (3 * a)) / uniformizer ω ∈
      regularAt ω := by
  have hcond (n : ℕ) : chi n ≠ 0 → ω ^ n ≠ 1 := fun hc h1 =>
    chi_ne_zero_not_dvd hc (dvd_trans (dvd_mul_right 3 e) (hω.dvd_of_pow_eq_one n h1))
  have hdiff : S (RatFunc.X : RatFunc 𝕜) (3 * (a + e * t)) - S RatFunc.X (3 * a) =
      ((∑ n ∈ Ioc (3 * a) (3 * a + 3 * e * t), tailElem ω n : regularAt ω) : RatFunc 𝕜) := by
    unfold S
    rw [show Icc 1 (3 * (a + e * t)) = Ioc 0 (3 * (a + e * t)) from rfl,
      show Icc 1 (3 * a) = Ioc 0 (3 * a) from rfl,
      ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (3 * a))
        (show 3 * a ≤ 3 * (a + e * t) by nlinarith)]
    rw [add_sub_cancel_left]
    push_cast
    rw [show 3 * (a + e * t) = 3 * a + 3 * e * t by ring]
    apply sum_congr rfl
    intro n _
    exact (tailElem_coe n (hcond n)).symm
  rw [hdiff]
  apply div_uniformizer_mem_of_eval_zero
  rw [map_sum]
  simp_rw [tailElem_eval _ (hcond _)]
  exact tailTerm_sum_blocks hω (by omega) (by omega) (3 * a) t

end QChi3.Denom
