module

public import QChi3.Statements
public import QZeta3.ContentProof

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

/-!
# The base-`b` content of `Δ_{K,M}` ([P] §4, Proposition 4)

`[P]` = the proof sketch behind the paper (numbering: `README.md`, "Numbering").

**Adapted from** `QCatalan/Content.lean` (uplift-universal, Apache-2.0; see `NOTICE_UPLIFT.md`).
Copied and adapted: the base-integrality lemmas for the moments, `g2(b^n)`, `S`, `Lpoly`, the
polynomial quotients by `F` (via the lift `integralF`), the derivative of `F` at a node and the
base-power denominator of a difference of powers. Changes: base `p ↦ b`, nodes `p^{2a} ↦ b^{3a}`,
Euler moments `μ ↦ ν`, `K` poles `↦ M` poles. QCatalan's final convexity bound (which only gives
5/6 of the content) is **not** used.

New here (the sharp bound, without `p`-adic limits):
* the tails `S_N − S_{3a}` (`N = 3M + E`, `E = 3M²`) are `r_a` times a number that is congruent
  modulo `b^E` to `φ(r_a)` for one fixed polynomial `φ` with base-integral coefficients
  (finite truncation of `g(y) = Σ j y^j`);
* residue sums `Σ_a f(r_a)/F′(r_a)` of base-integral polynomials are base-integral (Lagrange);
* `b^E/F′(r_a)` is base-integral, which absorbs the truncation errors;
* hence every entry `T_k` (`k ≥ 1`) is base-integral and `κ T_0` is; scaling row `0` by `κ`
  gives `Δ = κ^{K−1} det Q` with `Q` base-integral.

"Base-integral" (`QZeta3.baseIntegral b`) means the denominator is coprime to `b`, which handles
all primes `p ∣ b` at once.
-/

open Polynomial Finset
open QZeta3 (baseIntegral intCast_div_mem_baseIntegral pow_sub_one_coprime
  coeff_mem_baseIntegral_iff det_coeff_mem_baseIntegral)

namespace QChi3.BAdic

variable {b : ℕ}

/-! ### Elementary base-integrality -/

theorem natPow_mem (b n : ℕ) : (b : ℚ) ^ n ∈ baseIntegral b :=
  (baseIntegral b).pow_mem (natCast_mem _ b) n

theorem sign_mem (b M : ℕ) : ((-1 : ℚ)) ^ M ∈ baseIntegral b :=
  (baseIntegral b).pow_mem ((baseIntegral b).neg_mem (baseIntegral b).one_mem) M

/-- `(1 − b^n)^{−2}` is base-integral for `n ≥ 1`. -/
theorem inv_one_sub_sq_mem (hb : 2 ≤ b) {n : ℕ} (hn : 0 < n) :
    (((1 : ℚ) - (b : ℚ) ^ n) ^ 2)⁻¹ ∈ baseIntegral b := by
  have hpow : 1 ≤ b ^ n := one_le_pow₀ (by omega)
  have h := intCast_div_mem_baseIntegral 1 (((b ^ n - 1 : ℕ) : ℤ) ^ 2)
    (by simpa using (pow_sub_one_coprime b n (by omega) hn).pow_left 2)
  convert h using 1
  push_cast [Nat.cast_sub hpow]
  rw [one_div]
  congr 1
  ring

theorem one_sub_pow_ne_zero (hb : 2 ≤ b) {n : ℕ} (hn : 0 < n) : (1 : ℚ) - (b : ℚ) ^ n ≠ 0 := by
  have hb1 : (1 : ℚ) < b := by exact_mod_cast (show 1 < b by omega)
  have : (1 : ℚ) < (b : ℚ) ^ n := one_lt_pow₀ hb1 (by omega)
  intro h
  linarith

theorem g2_pow_mem (hb : 2 ≤ b) {n : ℕ} (hn : 0 < n) : g2 ((b : ℚ) ^ n) ∈ baseIntegral b := by
  have h := (baseIntegral b).mul_mem (natPow_mem b n) (inv_one_sub_sq_mem hb hn)
  rw [g2, div_eq_mul_inv]
  exact h

theorem S_mem (hb : 2 ≤ b) (N : ℕ) : S b N ∈ baseIntegral b := by
  unfold S
  exact (baseIntegral b).sum_mem fun n hn =>
    (baseIntegral b).mul_mem (intCast_mem _ _) (g2_pow_mem hb (mem_Icc.mp hn).1)

theorem nu_den_coprime (b j : ℕ) (hj : 0 < j) : Nat.Coprime (b ^ (2 * j) + b ^ j + 1) b := by
  have h : Nat.Coprime (b ^ (2 * j) + b ^ j + 1) (b ^ j) := by
    have he : b ^ (2 * j) + b ^ j + 1 = 1 + b ^ j * (b ^ j + 1) := by ring
    rw [he, Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left _
  exact h.coprime_dvd_right (dvd_pow_self b (by omega))

theorem nu_mem (b j : ℕ) : nu b j ∈ baseIntegral b := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [nu]
  · have h := intCast_div_mem_baseIntegral ((j : ℤ) * (b : ℤ) ^ j)
      ((b ^ (2 * j) + b ^ j + 1 : ℕ) : ℤ)
      (nu_den_coprime b j hj)
    simpa [nu] using h

theorem Lpoly_mem (b : ℕ) (f : ℚ[X]) (hf : ∀ i, f.coeff i ∈ baseIntegral b) :
    Lpoly b f ∈ baseIntegral b := by
  unfold Lpoly
  exact (baseIntegral b).sum_mem fun i _ => (baseIntegral b).mul_mem (hf i) (nu_mem b i)

/-! ### Polynomials with base-integral coefficients -/

theorem exists_lift {f : ℚ[X]} (hf : ∀ i, f.coeff i ∈ baseIntegral b) :
    ∃ g : (baseIntegral b)[X], g.map (baseIntegral b).subtype = f := by
  have h := (coeff_mem_baseIntegral_iff b f).mp hf
  rw [← Polynomial.lifts_iff_liftsRing] at h
  exact (Polynomial.mem_lifts f).mp h

theorem coeff_map_mem (g : (baseIntegral b)[X]) (i : ℕ) :
    (g.map (baseIntegral b).subtype).coeff i ∈ baseIntegral b := by
  rw [Polynomial.coeff_map]
  exact (g.coeff i).property

theorem modByMonic_coeff_mem {f q : ℚ[X]} (hf : ∀ i, f.coeff i ∈ baseIntegral b)
    (hq : ∀ i, q.coeff i ∈ baseIntegral b) (hqm : q.Monic) (i : ℕ) :
    (f %ₘ q).coeff i ∈ baseIntegral b := by
  obtain ⟨f', rfl⟩ := exists_lift hf
  obtain ⟨q', rfl⟩ := exists_lift hq
  have hq' : q'.Monic := Polynomial.monic_of_injective Subtype.val_injective hqm
  rw [← Polynomial.map_modByMonic _ hq']
  exact coeff_map_mem _ i

theorem divByMonic_coeff_mem {f q : ℚ[X]} (hf : ∀ i, f.coeff i ∈ baseIntegral b)
    (hq : ∀ i, q.coeff i ∈ baseIntegral b) (hqm : q.Monic) (i : ℕ) :
    (f /ₘ q).coeff i ∈ baseIntegral b := by
  obtain ⟨f', rfl⟩ := exists_lift hf
  obtain ⟨q', rfl⟩ := exists_lift hq
  have hq' : q'.Monic := Polynomial.monic_of_injective Subtype.val_injective hqm
  rw [← Polynomial.map_divByMonic _ hq']
  exact coeff_map_mem _ i

theorem C_mul_X_pow_mem {r : ℚ} (hr : r ∈ baseIntegral b) (j : ℕ) :
    C r * X ^ j ∈ Polynomial.liftsRing (baseIntegral b).subtype := by
  apply (coeff_mem_baseIntegral_iff b _).mp
  intro n
  rw [coeff_C_mul_X_pow]
  split_ifs
  · exact hr
  · exact (baseIntegral b).zero_mem

theorem X_pow_coeff_mem (b k i : ℕ) : ((X : ℚ[X]) ^ k).coeff i ∈ baseIntegral b := by
  rw [coeff_X_pow]
  split_ifs
  · exact (baseIntegral b).one_mem
  · exact (baseIntegral b).zero_mem

theorem X_coeff_mem (b i : ℕ) : ((X : ℚ[X])).coeff i ∈ baseIntegral b := by
  simpa using X_pow_coeff_mem b 1 i

/-! ### The pole polynomial `F` -/

noncomputable def integralF (b M : ℕ) : (baseIntegral b)[X] :=
  ∏ a ∈ Icc 1 M, (X - C (⟨(b : ℚ) ^ (3 * a), natPow_mem b (3 * a)⟩ : baseIntegral b))

theorem integralF_map (b M : ℕ) : (integralF b M).map (baseIntegral b).subtype = F b M := by
  simp [integralF, F, Polynomial.map_prod]

theorem F_monic (b M : ℕ) : (F b M).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

theorem F_natDegree (b M : ℕ) : (F b M).natDegree = M := by
  unfold F
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _,
    Finset.sum_congr rfl fun a _ => Polynomial.natDegree_X_sub_C ((b : ℚ) ^ (3 * a))]
  simp

theorem F_coeff_mem (b M i : ℕ) : (F b M).coeff i ∈ baseIntegral b := by
  rw [← integralF_map]
  exact coeff_map_mem _ i

theorem quotient_moment_mem (b M k : ℕ) : Lpoly b (X ^ k /ₘ F b M) ∈ baseIntegral b :=
  Lpoly_mem b _ (divByMonic_coeff_mem (X_pow_coeff_mem b k) (F_coeff_mem b M) (F_monic b M))

theorem node_injOn (hb : 2 ≤ b) (M : ℕ) :
    Set.InjOn (fun a : ℕ => (b : ℚ) ^ (3 * a)) (Icc 1 M : Finset ℕ) := by
  intro a _ c _ h
  have hb1 : (1 : ℚ) < b := by exact_mod_cast (show 1 < b by omega)
  have := (pow_right_strictMono₀ hb1).injective h
  omega

theorem F_eval_node (b M a : ℕ) (ha : a ∈ Icc 1 M) : (F b M).eval ((b : ℚ) ^ (3 * a)) = 0 :=
  Lagrange.eval_nodal_at_node (v := fun a => (b : ℚ) ^ (3 * a)) ha

theorem derivative_F_eval_eq_prod (b M a : ℕ) (ha : a ∈ Icc 1 M) :
    (derivative (F b M)).eval ((b : ℚ) ^ (3 * a)) =
      ∏ c ∈ (Icc 1 M).erase a, ((b : ℚ) ^ (3 * a) - (b : ℚ) ^ (3 * c)) := by
  change (derivative (Lagrange.nodal (Icc 1 M) (fun c => (b : ℚ) ^ (3 * c)))).eval
    ((b : ℚ) ^ (3 * a)) = _
  rw [Lagrange.eval_nodal_derivative_eval_node_eq (v := fun c => (b : ℚ) ^ (3 * c)) ha,
    Lagrange.eval_nodal]

/-- `κ = b^{3M(M+1)/2}`. -/
noncomputable def kappa (b M : ℕ) : ℚ := (b : ℚ) ^ (3 * (M * (M + 1) / 2))

theorem nrm_eq (b M : ℕ) : nrm b M = (-1) ^ M * kappa b M := rfl

theorem F_eval_zero (b M : ℕ) : (F b M).eval 0 = (-1) ^ M * kappa b M := by
  unfold F kappa
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  have h : ∀ a ∈ Icc 1 M, -((b : ℚ) ^ (3 * a)) = (-1) * ((b : ℚ) ^ 3) ^ a := fun a _ => by
    rw [← pow_mul]; ring
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_pow_eq_pow_sum, QZeta3.sum_Icc_id_eq_AK, Nat.card_Icc, ← pow_mul]
  simp [QZeta3.AK]

/-! ### Residue sums (Lagrange interpolation) -/

/-- `Σ_a f(r_a)/F′(r_a)` is base-integral when `f` has base-integral coefficients. -/
theorem residue_sum_mem (hb : 2 ≤ b) (M : ℕ) {f : ℚ[X]} (hf : ∀ i, f.coeff i ∈ baseIntegral b) :
    (∑ a ∈ Icc 1 M, f.eval ((b : ℚ) ^ (3 * a)) /
      (derivative (F b M)).eval ((b : ℚ) ^ (3 * a))) ∈ baseIntegral b := by
  have hc : #(Icc 1 M) = M := by simp
  have hdeg : (f %ₘ F b M).degree < (#(Icc 1 M) : ℕ) := by
    have h := Polynomial.degree_modByMonic_lt f (F_monic b M)
    rw [Polynomial.degree_eq_natDegree (F_monic b M).ne_zero, F_natDegree] at h
    rw [hc]
    exact h
  have key := Lagrange.coeff_eq_sum (s := Icc 1 M) (node_injOn hb M) hdeg
  have he : (∑ a ∈ Icc 1 M, f.eval ((b : ℚ) ^ (3 * a)) /
      (derivative (F b M)).eval ((b : ℚ) ^ (3 * a))) = (f %ₘ F b M).coeff (#(Icc 1 M) - 1) := by
    rw [key]
    apply sum_congr rfl
    intro a ha
    rw [derivative_F_eval_eq_prod b M a ha]
    congr 1
    exact (Polynomial.eval₂_modByMonic_eq_self_of_root (F_eval_node b M a ha)).symm
  rw [he]
  exact modByMonic_coeff_mem hf (F_coeff_mem b M) (F_monic b M) _

/-! ### The derivative at a node -/

/-- A sharp base-power denominator for a difference of distinct powers
(QCatalan `pow_min_div_difference_mem`, with `p ↦ b`). -/
theorem pow_min_div_difference_mem (hb : 2 ≤ b) (u v : ℕ) (huv : u ≠ v) :
    (b : ℚ) ^ min u v / ((b : ℚ) ^ u - (b : ℚ) ^ v) ∈ baseIntegral b := by
  wlog hlt : u < v generalizing u v
  · have hvu : v < u := by omega
    have h := (baseIntegral b).neg_mem (this v u huv.symm hvu)
    simpa only [min_comm, ← neg_sub ((b : ℚ) ^ v), div_neg] using h
  rw [min_eq_left (Nat.le_of_lt hlt)]
  have hpow : 1 ≤ b ^ (v - u) := one_le_pow₀ (show 1 ≤ b by omega)
  have h := intCast_div_mem_baseIntegral (-1) ((b ^ (v - u) - 1 : ℕ) : ℤ)
    (by simpa using pow_sub_one_coprime b (v - u) (by omega) (by omega))
  convert h using 1
  push_cast [Nat.cast_sub hpow]
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have he : (b : ℚ) ^ v = (b : ℚ) ^ u * (b : ℚ) ^ (v - u) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
  have hb1 : (1 : ℚ) < b := by exact_mod_cast (show 1 < b by omega)
  have hx : (1 : ℚ) < (b : ℚ) ^ (v - u) := one_lt_pow₀ hb1 (by omega)
  have hd1 : (b : ℚ) ^ u - (b : ℚ) ^ u * (b : ℚ) ^ (v - u) ≠ 0 := by
    rw [show (b : ℚ) ^ u - (b : ℚ) ^ u * (b : ℚ) ^ (v - u) =
      (b : ℚ) ^ u * (1 - (b : ℚ) ^ (v - u)) by ring]
    exact mul_ne_zero (pow_ne_zero _ hb0) (by intro h; linarith)
  have hd2 : (b : ℚ) ^ (v - u) - 1 ≠ 0 := by intro h; linarith
  rw [he, div_eq_div_iff hd1 hd2]
  ring

/-- `b^{3M²}/F′(r_a)` is base-integral. -/
theorem derivative_scaled_inv_mem (hb : 2 ≤ b) (M a : ℕ) (ha : a ∈ Icc 1 M) :
    (b : ℚ) ^ (3 * M * M) / (derivative (F b M)).eval ((b : ℚ) ^ (3 * a)) ∈ baseIntegral b := by
  have hprod : (∏ c ∈ (Icc 1 M).erase a,
      (b : ℚ) ^ min (3 * a) (3 * c) / ((b : ℚ) ^ (3 * a) - (b : ℚ) ^ (3 * c))) ∈
      baseIntegral b := by
    apply (baseIntegral b).prod_mem
    intro c hc
    have hne : 3 * a ≠ 3 * c := by have := (mem_erase.mp hc).1; omega
    exact pow_min_div_difference_mem hb _ _ hne
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    ← derivative_F_eval_eq_prod b M a ha] at hprod
  have hD : (∑ c ∈ (Icc 1 M).erase a, min (3 * a) (3 * c)) ≤ 3 * M * M := by
    calc (∑ c ∈ (Icc 1 M).erase a, min (3 * a) (3 * c))
        ≤ #((Icc 1 M).erase a) • (3 * M) := Finset.sum_le_card_nsmul _ _ _ (fun c hc => by
            have := (mem_Icc.mp (mem_of_mem_erase hc)).2; omega)
      _ ≤ M * (3 * M) := by
            rw [smul_eq_mul]
            apply Nat.mul_le_mul_right
            calc #((Icc 1 M).erase a) ≤ #(Icc 1 M) := card_erase_le
              _ = M := by simp
      _ = 3 * M * M := by ring
  have h := (baseIntegral b).mul_mem
    (natPow_mem b (3 * M * M - ∑ c ∈ (Icc 1 M).erase a, min (3 * a) (3 * c))) hprod
  convert h using 1
  rw [mul_div_assoc', ← pow_add, Nat.sub_add_cancel hD]

/-! ### Finite truncation of the tails -/

/-- `Near b e z` : `z ∈ b^e · (base-integral)`. -/
def Near (b e : ℕ) (z : ℚ) : Prop := z / (b : ℚ) ^ e ∈ baseIntegral b

theorem near_add {e : ℕ} {z w : ℚ} (hz : Near b e z) (hw : Near b e w) : Near b e (z + w) := by
  unfold Near at *; rw [add_div]; exact (baseIntegral b).add_mem hz hw

theorem near_mul {e : ℕ} {r z : ℚ} (hr : r ∈ baseIntegral b) (hz : Near b e z) :
    Near b e (r * z) := by
  unfold Near at *; rw [mul_div_assoc]; exact (baseIntegral b).mul_mem hr hz

theorem near_sum {e : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, Near b e (f i)) :
    Near b e (∑ i ∈ s, f i) := by
  unfold Near at *; rw [Finset.sum_div]; exact (baseIntegral b).sum_mem hf

theorem geom_trunc (y : ℚ) (J : ℕ) :
    (1 - y) ^ 2 * ∑ j ∈ range J, ((j : ℚ) + 1) * y ^ (j + 1) =
      y - y ^ (J + 1) * ((J + 1) - J * y) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- `g(xt)/x = Σ_{j<J} (j+1) t^{j+1} x^j + O(b^J)` for `x = b^{α'+1}`, `t = b^m`. -/
theorem g2_trunc (hb : 2 ≤ b) (α' m J : ℕ) :
    Near b J (g2 ((b : ℚ) ^ (α' + 1 + m)) / (b : ℚ) ^ (α' + 1) -
      ∑ j ∈ range J, ((j : ℚ) + 1) * (b : ℚ) ^ (m * (j + 1)) * ((b : ℚ) ^ (α' + 1)) ^ j) := by
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  set y := (b : ℚ) ^ (α' + 1 + m) with hy
  have hy1 : (1 : ℚ) - y ≠ 0 := one_sub_pow_ne_zero hb (by omega)
  have hI := inv_one_sub_sq_mem hb (n := α' + 1 + m) (by omega)
  rw [← hy] at hI
  set I := (((1 : ℚ) - y) ^ 2)⁻¹ with hIdef
  have hinv : (1 - y) ^ 2 * I = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hy1)
  have key : g2 y - ∑ j ∈ range J, ((j : ℚ) + 1) * y ^ (j + 1) =
      y ^ (J + 1) * ((J + 1) - J * y) * I := by
    rw [g2, div_eq_mul_inv]
    linear_combination (∑ j ∈ range J, ((j : ℚ) + 1) * y ^ (j + 1)) * hinv - I * geom_trunc y J
  have hsum : ∑ j ∈ range J, ((j : ℚ) + 1) * (b : ℚ) ^ (m * (j + 1)) * ((b : ℚ) ^ (α' + 1)) ^ j =
      (∑ j ∈ range J, ((j : ℚ) + 1) * y ^ (j + 1)) / (b : ℚ) ^ (α' + 1) := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro j _
    rw [hy]
    field_simp
    ring
  unfold Near
  rw [hsum, ← sub_div, key]
  have hc : ((J : ℚ) + 1 - J * y) ∈ baseIntegral b :=
    (baseIntegral b).sub_mem ((baseIntegral b).add_mem (natCast_mem _ J) (baseIntegral b).one_mem)
      ((baseIntegral b).mul_mem (natCast_mem _ J) (by rw [hy]; exact natPow_mem b _))
  have he : y ^ (J + 1) * ((J + 1) - J * y) * I / (b : ℚ) ^ (α' + 1) / (b : ℚ) ^ J =
      ((b : ℚ) ^ α') ^ J * (b : ℚ) ^ (m * (J + 1)) * ((J + 1) - J * y) * I := by
    rw [hy]
    field_simp
    ring
  rw [he]
  exact (baseIntegral b).mul_mem ((baseIntegral b).mul_mem ((baseIntegral b).mul_mem
    ((baseIntegral b).pow_mem (natPow_mem b α') J) (natPow_mem b _)) hc) hI

/-- The far tail terms are `O(b^E)` after division by `r_a`. -/
theorem tail_near (hb : 2 ≤ b) (A E i : ℕ) (hi : 1 ≤ i) :
    Near b E (g2 ((b : ℚ) ^ (A + (E + i))) / (b : ℚ) ^ A) := by
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hy1 : (1 : ℚ) - (b : ℚ) ^ (A + (E + i)) ≠ 0 := one_sub_pow_ne_zero hb (by omega)
  have hI := inv_one_sub_sq_mem hb (n := A + (E + i)) (by omega)
  unfold Near
  have he : g2 ((b : ℚ) ^ (A + (E + i))) / (b : ℚ) ^ A / (b : ℚ) ^ E =
      (b : ℚ) ^ i * (((1 : ℚ) - (b : ℚ) ^ (A + (E + i))) ^ 2)⁻¹ := by
    rw [g2]
    field_simp
    ring
  rw [he]
  exact (baseIntegral b).mul_mem (natPow_mem b i) hI

theorem sum_Icc_add (f : ℕ → ℚ) (A L : ℕ) :
    ∑ n ∈ Icc 1 (A + L), f n = ∑ n ∈ Icc 1 A, f n + ∑ i ∈ Icc 1 L, f (A + i) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← add_assoc, sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega),
      Nat.add_assoc A L 1]
    ring

theorem chi_three_mul_add (a m : ℕ) : chi (3 * a + m) = chi m := by
  unfold chi
  rw [Nat.mul_add_mod]

/-- The truncation exponent `E = 3M²` (bounds the base-exponent of every `F′(r_a)`). -/
def Ex (M : ℕ) : ℕ := 3 * M * M

/-- The reference tail index `N = 3M + E`. -/
def NN (M : ℕ) : ℕ := 3 * M + Ex M

/-- `H_a = (S_N − S_{3a})/r_a`. -/
noncomputable def H (b M a : ℕ) : ℚ := (S b (NN M) - S b (3 * a)) / (b : ℚ) ^ (3 * a)

/-- The approximating polynomial: `H_a ≡ φ(r_a) mod b^E`. -/
noncomputable def phi (b M : ℕ) : ℚ[X] :=
  ∑ m ∈ Icc 1 (Ex M), ∑ j ∈ range (Ex M),
    C ((chi m : ℚ) * (((j : ℚ) + 1) * (b : ℚ) ^ (m * (j + 1)))) * X ^ j

theorem phi_mem (b M : ℕ) : phi b M ∈ Polynomial.liftsRing (baseIntegral b).subtype := by
  unfold phi
  refine Subring.sum_mem _ fun m _ => Subring.sum_mem _ fun j _ => C_mul_X_pow_mem ?_ j
  exact (baseIntegral b).mul_mem (intCast_mem _ _) ((baseIntegral b).mul_mem
    ((baseIntegral b).add_mem (natCast_mem _ j) (baseIntegral b).one_mem) (natPow_mem b _))

theorem phi_eval (b M : ℕ) (x : ℚ) : (phi b M).eval x =
    ∑ m ∈ Icc 1 (Ex M), (chi m : ℚ) *
      ∑ j ∈ range (Ex M), ((j : ℚ) + 1) * (b : ℚ) ^ (m * (j + 1)) * x ^ j := by
  unfold phi
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro m _
  rw [eval_finsetSum, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  ring

theorem H_near (hb : 2 ≤ b) (M a : ℕ) (ha : a ∈ Icc 1 M) :
    Near b (Ex M) (H b M a - (phi b M).eval ((b : ℚ) ^ (3 * a))) := by
  have ha1 := (mem_Icc.mp ha).1
  have ha2 := (mem_Icc.mp ha).2
  set E := Ex M
  set L' := 3 * M - 3 * a
  have hN : NN M = 3 * a + (E + L') := by simp only [NN, E, L']; omega
  have hS : S b (NN M) - S b (3 * a) =
      ∑ m ∈ Icc 1 E, (chi m : ℚ) * g2 ((b : ℚ) ^ (3 * a + m)) +
        ∑ i ∈ Icc 1 L', (chi (E + i) : ℚ) * g2 ((b : ℚ) ^ (3 * a + (E + i))) := by
    unfold S
    rw [hN, sum_Icc_add (fun n => (chi n : ℚ) * g2 ((b : ℚ) ^ n)) (3 * a) (E + L'),
      sum_Icc_add (fun n => (chi (3 * a + n) : ℚ) * g2 ((b : ℚ) ^ (3 * a + n))) E L']
    simp only [chi_three_mul_add, add_sub_cancel_left]
  have hx : (3 * a) = (3 * a - 1) + 1 := by omega
  have heq : H b M a - (phi b M).eval ((b : ℚ) ^ (3 * a)) =
      ∑ m ∈ Icc 1 E, (chi m : ℚ) * (g2 ((b : ℚ) ^ (3 * a + m)) / (b : ℚ) ^ (3 * a) -
        ∑ j ∈ range E, ((j : ℚ) + 1) * (b : ℚ) ^ (m * (j + 1)) * ((b : ℚ) ^ (3 * a)) ^ j) +
      ∑ i ∈ Icc 1 L', (chi (E + i) : ℚ) * (g2 ((b : ℚ) ^ (3 * a + (E + i))) / (b : ℚ) ^ (3 * a)) := by
    rw [H, hS, phi_eval, add_div, Finset.sum_div, Finset.sum_div]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_div_assoc]
    ring
  rw [heq]
  refine near_add (near_sum _ _ fun m hm => near_mul (intCast_mem _ _) ?_)
    (near_sum _ _ fun i hi => near_mul (intCast_mem _ _) (tail_near hb _ _ i (mem_Icc.mp hi).1))
  have h := g2_trunc hb (3 * a - 1) m E
  rw [← hx] at h
  exact h

/-- `B_k = Σ_a r_a^k H_a/F′(r_a)` is base-integral for every `k`. -/
theorem B_mem (hb : 2 ≤ b) (M k : ℕ) :
    (∑ a ∈ Icc 1 M, (b : ℚ) ^ (3 * a * k) * H b M a /
      (derivative (F b M)).eval ((b : ℚ) ^ (3 * a))) ∈ baseIntegral b := by
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hbE : (b : ℚ) ^ (Ex M) ≠ 0 := pow_ne_zero _ hb0
  have hsplit : (∑ a ∈ Icc 1 M, (b : ℚ) ^ (3 * a * k) * H b M a /
      (derivative (F b M)).eval ((b : ℚ) ^ (3 * a))) =
      (∑ a ∈ Icc 1 M, (X ^ k * phi b M).eval ((b : ℚ) ^ (3 * a)) /
        (derivative (F b M)).eval ((b : ℚ) ^ (3 * a))) +
      ∑ a ∈ Icc 1 M, (b : ℚ) ^ (3 * a * k) *
        ((H b M a - (phi b M).eval ((b : ℚ) ^ (3 * a))) / (b : ℚ) ^ (Ex M)) *
        ((b : ℚ) ^ (Ex M) / (derivative (F b M)).eval ((b : ℚ) ^ (3 * a))) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    have h2 : (H b M a - (phi b M).eval ((b : ℚ) ^ (3 * a))) / (b : ℚ) ^ (Ex M) *
        ((b : ℚ) ^ (Ex M) / (derivative (F b M)).eval ((b : ℚ) ^ (3 * a))) =
        (H b M a - (phi b M).eval ((b : ℚ) ^ (3 * a))) /
          (derivative (F b M)).eval ((b : ℚ) ^ (3 * a)) := by
      rw [div_mul_div_comm, mul_comm ((b : ℚ) ^ (Ex M)) ((derivative (F b M)).eval _),
        mul_div_mul_right _ _ hbE]
    rw [eval_mul, eval_pow, eval_X, ← pow_mul, mul_assoc ((b : ℚ) ^ (3 * a * k)), h2]
    ring
  rw [hsplit]
  apply (baseIntegral b).add_mem
  · apply residue_sum_mem hb M
    apply (coeff_mem_baseIntegral_iff b _).mpr
    exact Subring.mul_mem _ ((coeff_mem_baseIntegral_iff b _).mp (X_pow_coeff_mem b k))
      (phi_mem b M)
  · apply (baseIntegral b).sum_mem
    intro a ha
    exact (baseIntegral b).mul_mem ((baseIntegral b).mul_mem (natPow_mem b _) (H_near hb M a ha))
      (by simpa [Ex] using derivative_scaled_inv_mem hb M a ha)

/-! ### The entries -/

/-- `A_k = Σ_a res_k(a)/r_a = −mLin_k`. -/
noncomputable def A (b M k : ℕ) : ℚ := ∑ a ∈ Icc 1 M, res b M k a / (b : ℚ) ^ (3 * a)

theorem mLin_eq (b M k : ℕ) : mLin b M k = -A b M k := rfl

theorem A_succ_mem (hb : 2 ≤ b) (M j : ℕ) : A b M (j + 1) ∈ baseIntegral b := by
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have h := residue_sum_mem hb M (X_pow_coeff_mem b j)
  convert h using 1
  unfold A
  apply sum_congr rfl
  intro a _
  unfold res
  rw [eval_pow, eval_X, ← pow_mul]
  have hr : (b : ℚ) ^ (3 * a) ≠ 0 := pow_ne_zero _ hb0
  rw [show 3 * a * (j + 1) = 3 * a * j + 3 * a by ring, pow_add]
  field_simp

theorem kappa_mem (b M : ℕ) : kappa b M ∈ baseIntegral b := natPow_mem b _

theorem kappa_A_zero_mem (hb : 2 ≤ b) (M : ℕ) : kappa b M * A b M 0 ∈ baseIntegral b := by
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  set f0 : ℚ[X] := C (-(-1 : ℚ) ^ M) * (F b M /ₘ X) with hf0
  have hf : ∀ i, f0.coeff i ∈ baseIntegral b := by
    intro i
    rw [hf0, coeff_C_mul]
    exact (baseIntegral b).mul_mem ((baseIntegral b).neg_mem (sign_mem b M))
      (divByMonic_coeff_mem (F_coeff_mem b M) (X_coeff_mem b) monic_X i)
  have h := residue_sum_mem hb M hf
  convert h using 1
  unfold A
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro a ha
  have hr : (b : ℚ) ^ (3 * a) ≠ 0 := pow_ne_zero _ hb0
  have hev := congrArg (eval ((b : ℚ) ^ (3 * a))) (modByMonic_add_div (F b M) (X : ℚ[X]))
  rw [modByMonic_X, eval_add, eval_C, eval_mul, eval_X, F_eval_node b M a ha, F_eval_zero] at hev
  have hphi : (F b M /ₘ X).eval ((b : ℚ) ^ (3 * a)) = -((-1) ^ M * kappa b M) / (b : ℚ) ^ (3 * a) := by
    field_simp
    linear_combination hev
  have hsq : ((-1 : ℚ) ^ M) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [hf0, eval_mul, eval_C, hphi]
  unfold res
  simp only [mul_zero, pow_zero]
  linear_combination (-(kappa b M / (b : ℚ) ^ (3 * a) /
    (derivative (F b M)).eval ((b : ℚ) ^ (3 * a)))) * hsq

theorem mLin_mem (hb : 2 ≤ b) (M k : ℕ) (hk : 1 ≤ k) : mLin b M k ∈ baseIntegral b := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [mLin_eq]
  exact (baseIntegral b).neg_mem (A_succ_mem hb M j)

theorem kappa_mLin_mem (hb : 2 ≤ b) (M k : ℕ) : kappa b M * mLin b M k ∈ baseIntegral b := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [mLin_eq, mul_neg]; exact (baseIntegral b).neg_mem (kappa_A_zero_mem hb M)
  · exact (baseIntegral b).mul_mem (kappa_mem b M) (mLin_mem hb M k hk)

theorem mConst_eq (b M k : ℕ) : mConst b M k = Lpoly b (X ^ k /ₘ F b M) +
    S b (NN M) * A b M k - ∑ a ∈ Icc 1 M, (b : ℚ) ^ (3 * a * k) * H b M a /
      (derivative (F b M)).eval ((b : ℚ) ^ (3 * a)) := by
  unfold mConst A
  rw [add_sub_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro a _
  unfold H res
  ring

theorem mConst_mem (hb : 2 ≤ b) (M k : ℕ) (hk : 1 ≤ k) : mConst b M k ∈ baseIntegral b := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [mConst_eq]
  exact (baseIntegral b).sub_mem ((baseIntegral b).add_mem (quotient_moment_mem b M _)
    ((baseIntegral b).mul_mem (S_mem hb _) (A_succ_mem hb M j))) (B_mem hb M _)

theorem kappa_mConst_mem (hb : 2 ≤ b) (M k : ℕ) : kappa b M * mConst b M k ∈ baseIntegral b := by
  rw [mConst_eq, mul_sub, mul_add, mul_left_comm]
  exact (baseIntegral b).sub_mem ((baseIntegral b).add_mem
    ((baseIntegral b).mul_mem (kappa_mem b M) (quotient_moment_mem b M _))
    ((baseIntegral b).mul_mem (S_mem hb _) (by
      rw [← neg_neg (A b M k), ← mLin_eq, mul_neg]
      exact (baseIntegral b).neg_mem (kappa_mLin_mem hb M k))))
    ((baseIntegral b).mul_mem (kappa_mem b M) (B_mem hb M k))

/-! ### Row scaling and the determinant -/

/-- Row weight: row `0` carries the extra `κ`. -/
noncomputable def rowW (b M : ℕ) {K : ℕ} (i : Fin K) : ℚ := if i.val = 0 then kappa b M else 1

/-- The rescaled matrix `Q`, with `Δ = κ^{K−1} det Q`. -/
noncomputable def Q (b K M : ℕ) : Matrix (Fin K) (Fin K) ℚ[X] :=
  Matrix.of fun i j =>
    C ((-1) ^ M * (rowW b M i * mLin b M (i.val + j.val))) * X +
      C ((-1) ^ M * (rowW b M i * mConst b M (i.val + j.val)))

theorem Q_coeff_mem (hb : 2 ≤ b) (K M : ℕ) (i j : Fin K) (n : ℕ) :
    (Q b K M i j).coeff n ∈ baseIntegral b := by
  have hrow : ∀ f : ℕ → ℚ, (∀ k, 1 ≤ k → f k ∈ baseIntegral b) →
      (∀ k, kappa b M * f k ∈ baseIntegral b) →
      (-1) ^ M * (rowW b M i * f (i.val + j.val)) ∈ baseIntegral b := by
    intro f h1 hk
    apply (baseIntegral b).mul_mem (sign_mem b M)
    unfold rowW
    split_ifs with hi
    · exact hk _
    · rw [one_mul]; exact h1 _ (by omega)
  simp only [Q, Matrix.of_apply, coeff_add, coeff_C_mul_X, coeff_C]
  apply (baseIntegral b).add_mem
  · split_ifs
    · exact hrow _ (mLin_mem hb M) (kappa_mLin_mem hb M)
    · exact (baseIntegral b).zero_mem
  · split_ifs
    · exact hrow _ (mConst_mem hb M) (kappa_mConst_mem hb M)
    · exact (baseIntegral b).zero_mem

theorem prod_rowV (b M K : ℕ) :
    (∏ i : Fin K, (if i.val = 0 then (1 : ℚ) else kappa b M)) = kappa b M ^ (K - 1) := by
  cases K with
  | zero => simp
  | succ n =>
    rw [Fin.prod_univ_succ]
    simp

theorem Delta_eq (b K M : ℕ) : Delta b K M = C (kappa b M ^ (K - 1)) * (Q b K M).det := by
  have hM : (X : ℚ[X]) • (hankelLin b K M).map C + (hankelConst b K M).map C =
      Matrix.of fun i j => C (if i.val = 0 then (1 : ℚ) else kappa b M) * Q b K M i j := by
    apply Matrix.ext
    intro i j
    change X * C (nrm b M * mLin b M (i.val + j.val)) +
      C (nrm b M * mConst b M (i.val + j.val)) = _
    simp only [Matrix.of_apply, Q, rowW, nrm_eq]
    by_cases hi : i.val = 0
    · simp only [hi, ite_true, map_mul, map_one]
      ring
    · simp only [hi, ite_false, map_mul, map_one]
      ring
  unfold Delta
  rw [hM, Matrix.det_mul_column, ← map_prod, prod_rowV]

/-! ### The theorem -/

theorem padicValRat_nonneg_of_mem {p : ℕ} [Fact p.Prime] (hpb : p ∣ b) {d : ℚ}
    (hd : d ∈ baseIntegral b) : 0 ≤ padicValRat p d := by
  have hnd : ¬ p ∣ d.den := by
    intro hdvd
    have h := Nat.dvd_gcd hdvd hpb
    rw [Nat.Coprime.gcd_eq_one hd] at h
    exact (Fact.out : p.Prime).not_dvd_one h
  unfold padicValRat
  rw [padicValNat.eq_zero_of_not_dvd hnd]
  simp

theorem badicContent {b : ℕ} (hb : 2 ≤ b) : BAdicContent b := by
  intro K M i p hp hpb _hMK hc
  have : Fact p.Prime := ⟨hp⟩
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hd : (Q b K M).det.coeff i ∈ baseIntegral b :=
    det_coeff_mem_baseIntegral b _ (fun a c n => Q_coeff_mem hb K M a c n) i
  have hcoeff : (Delta b K M).coeff i = kappa b M ^ (K - 1) * (Q b K M).det.coeff i := by
    rw [Delta_eq, coeff_C_mul]
  rw [hcoeff] at hc ⊢
  have hk0 : kappa b M ^ (K - 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hb0)
  have hd0 : (Q b K M).det.coeff i ≠ 0 := right_ne_zero_of_mul hc
  rw [padicValRat.mul hk0 hd0, padicValRat.pow, kappa, padicValRat.pow, padicValRat.of_nat]
  have hv := padicValRat_nonneg_of_mem hpb hd
  unfold contentExp
  set T := M * (M + 1) / 2
  set U := K - 1
  set v := multiplicity p b
  push_cast
  have : (3 * (T : ℤ) * U * v) = U * (3 * T * v) := by ring
  linarith

end QChi3.BAdic
