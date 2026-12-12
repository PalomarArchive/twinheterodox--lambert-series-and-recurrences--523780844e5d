module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasB.Even.Functional
public import LucasB.Even.Weights

@[expose] public section

/-!
# Lemma 4.3 of [P] for the round-robin basis (`d = 2e` even)

`G n = ∏_{b ≤ n} (s − x_b)` (the round-robin basis `Z_i = {1, …, i}`), `x_b = τ^{−2b}`.  The node `x_b`
lies in the cluster of the point `z = ω^{2σ}` iff `e ∣ σ + b` (`point_simple`, `point_unit`);
`cnt e σ n` counts these nodes among `b ≤ n`.

* `wt_quot` ([P] Lemma 4.3(2)): `wt_z(q_{ij}) ≥ N` at every `z = ω^{2σ}` if
  `N ≤ n_ϱ(i) + n_ϱ(j) − m_ϱ` for every cluster, where `q_{ij} = G_i G_j /ₘ F` (proof: `q F = G_i G_j − r`
  with `r` the Lagrange interpolant, then divide by the `K` linear factors of `F`, `wt_of_mul_prod`).
* `vge_residue` ([P] Lemma 4.3(1)): the residue `(G_i G_j)(x_a)/F'(x_a)` has valuation
  `≥ n_ϱ(i) + n_ϱ(j) − m_ϱ + 1` (`ϱ` the cluster of `a`).
* `entry_vge`: every coefficient of `L_X(G_i G_j / F)` has valuation `≥ E` whenever
  `E + 2 ≤ n_ϱ(i) + n_ϱ(j) − m_ϱ` for every cluster ([P] Lemma 4.3(1),(3) with Lemma 4.2(a)).
-/

open Polynomial Finset

namespace LucasB.Even

open LucasInd LucasInd.Denom

variable (c₃ c₁ : ℤ)

local notation "Xr" => (RatFunc.X : RatFunc ℂ)

/-- The round-robin basis polynomial `∏_{b=1}^n (s − x_b)`. -/
noncomputable def G (n : ℕ) : (RatFunc ℂ)[X] := ∏ b ∈ Icc 1 n, (X - C (node 1 Xr b))

theorem node_one (b : ℕ) : node 1 Xr b = (Xr ^ (2 * b))⁻¹ := by
  simp only [node, wpar, Int.cast_one, one_mul, pow_mul]

theorem X_pow_ne_zero (n : ℕ) : Xr ^ n ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero

theorem node_injOn (K : ℕ) : Set.InjOn (node 1 Xr) (Icc 1 K : Set ℕ) := by
  intro a _ b _ h
  rw [node_one, node_one] at h
  have h1 := inv_injective h
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_pow] at h1
  have h2 := congrArg natDegree (RatFunc.algebraMap_injective ℂ h1)
  rw [natDegree_X_pow, natDegree_X_pow] at h2
  omega

theorem G_monic (n : ℕ) : (G n).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem G_natDegree (n : ℕ) : (G n).natDegree = n := by
  unfold G
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _,
    Finset.sum_congr rfl fun _ _ => natDegree_X_sub_C _]
  simp

variable {ω : ℂ} {e : ℕ} (hω : IsPrimitiveRoot ω (2 * e)) (he : 0 < e)
include hω he

theorem ne_zero_e : ω ≠ 0 := hω.ne_zero (by omega)

omit he in
theorem pow_two_eq_one_iff (n : ℕ) : ω ^ (2 * n) = 1 ↔ e ∣ n := by
  rw [hω.pow_eq_one_iff_dvd]; exact Nat.mul_dvd_mul_iff_left two_pos

theorem G_coeff_mem (n k : ℕ) : (G n).coeff k ∈ regularAt ω := by
  apply (coeff_mem_iff_lifts (regularAt ω) _).mpr
  apply Subring.prod_mem
  intro b _
  exact Subring.sub_mem _ (Denom.X_mem_lifts _)
    (C_mem_lifts _ _ (node_mem_regularAt (Or.inl rfl) ω (ne_zero_e hω he) b))

/-! ### The cluster of a point `z = ω^{2σ}` -/

omit hω he in
theorem point_eq (σ b : ℕ) : RatFunc.C (ω ^ (2 * σ)) - node 1 Xr b =
    (Xr ^ (2 * b))⁻¹ * algebraMap ℂ[X] (RatFunc ℂ) (C (ω ^ (2 * σ)) * X ^ (2 * b) - 1) := by
  rw [node_one]
  simp only [map_sub, map_mul, map_pow, map_one, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  field_simp [X_pow_ne_zero (2 * b)]

omit hω he in
theorem point_eval (σ b : ℕ) : (C (ω ^ (2 * σ)) * X ^ (2 * b) - 1 : ℂ[X]).eval ω =
    ω ^ (2 * (σ + b)) - 1 := by
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, mul_add, pow_add]

theorem point_deriv (σ b : ℕ) (hb : 1 ≤ b) :
    (derivative (C (ω ^ (2 * σ)) * X ^ (2 * b) - 1 : ℂ[X])).eval ω ≠ 0 := by
  have hω0 := ne_zero_e hω he
  simp only [derivative_sub, derivative_one, sub_zero, derivative_C_mul_X_pow, eval_mul, eval_C,
    eval_pow, eval_X]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hω0) ?_) (pow_ne_zero _ hω0)
  exact_mod_cast (show 2 * b ≠ 0 by omega)

theorem point_ne_zero (σ b : ℕ) (hb : 1 ≤ b) : RatFunc.C (ω ^ (2 * σ)) - node 1 Xr b ≠ 0 := by
  rw [point_eq]
  refine mul_ne_zero (inv_ne_zero (X_pow_ne_zero _)) (RatFunc.algebraMap_ne_zero ?_)
  intro h0
  have := point_deriv hω he σ b hb
  rw [h0] at this
  simp at this

theorem point_mem (σ b : ℕ) : RatFunc.C (ω ^ (2 * σ)) - node 1 Xr b ∈ regularAt ω :=
  (regularAt ω).sub_mem (C_mem_regularAt ω _) (node_mem_regularAt (Or.inl rfl) ω (ne_zero_e hω he) b)

/-- A node of the cluster: `v(z − x_b) = 1`. -/
theorem point_simple (σ b : ℕ) (hb : 1 ≤ b) (hcl : e ∣ σ + b) :
    VGe ω (RatFunc.C (ω ^ (2 * σ)) - node 1 Xr b) 1 ∧
      uniformizer ω ^ 1 / (RatFunc.C (ω ^ (2 * σ)) - node 1 Xr b) ∈ regularAt ω := by
  have hω0 := ne_zero_e hω he
  have hev : (C (ω ^ (2 * σ)) * X ^ (2 * b) - 1 : ℂ[X]).eval ω = 0 := by
    rw [point_eval, (pow_two_eq_one_iff hω _).mpr hcl, sub_self]
  have hXi : (Xr ^ (2 * b))⁻¹ ∈ regularAt ω := by
    rw [← inv_pow]; exact (regularAt ω).pow_mem (inv_base_mem_regularAt ω hω0) _
  rw [point_eq]
  constructor
  · simpa using vge_mul (vge_of_mem hXi) (vge_one_of_eval_eq_zero _ hev)
  · have h := uniformizer_div_mem_of_simple_root ω _ hev (point_deriv hω he σ b hb)
    have h2 := (regularAt ω).mul_mem ((regularAt ω).pow_mem (base_mem_regularAt ω) (2 * b)) h
    convert h2 using 1
    have := X_pow_ne_zero (2 * b)
    field_simp

omit he in
/-- A node outside the cluster: `z − x_b` is a unit. -/
theorem point_unit (σ b : ℕ) (hcl : ¬ e ∣ σ + b) :
    (RatFunc.C (ω ^ (2 * σ)) - node 1 Xr b)⁻¹ ∈ regularAt ω := by
  have hev : (C (ω ^ (2 * σ)) * X ^ (2 * b) - 1 : ℂ[X]).eval ω ≠ 0 := by
    rw [point_eval, sub_ne_zero]
    exact fun h => hcl ((pow_two_eq_one_iff hω _).mp h)
  rw [point_eq, mul_inv, inv_inv]
  exact (regularAt ω).mul_mem ((regularAt ω).pow_mem (base_mem_regularAt ω) _)
    (inv_polynomial_mem_regularAt ω _ hev)

omit hω he in
theorem factor_comp (z : ℂ) (x : RatFunc ℂ) :
    (X - C x).comp (Tsub z) = C (RatFunc.C z - x) + C (RatFunc.C z) * X := by
  simp only [Tsub, sub_comp, X_comp, C_comp, map_sub]; ring

theorem wt_factor (σ b : ℕ) (hb : 1 ≤ b) :
    Wt ω ((X - C (node 1 Xr b)).comp (Tsub (ω ^ (2 * σ))))
      (if e ∣ σ + b then 1 else 0 : ℕ) := by
  rw [factor_comp]
  split_ifs with hcl
  · exact wt_linear le_rfl (by simpa using (point_simple hω he σ b hb hcl).1)
      (C_mem_regularAt ω _)
  · exact wt_linear (by norm_num) (by simpa using vge_of_mem (point_mem hω he σ b))
      (C_mem_regularAt ω _)

omit hω he in
theorem card_filter_eq_sum (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((s.filter p).card : ℤ) = ∑ b ∈ s, ((if p b then 1 else 0 : ℕ) : ℤ) := by
  rw [card_filter]; push_cast; rfl

theorem wt_prod_factors (σ : ℕ) (S : Finset ℕ) (hS : ∀ b ∈ S, 1 ≤ b) :
    Wt ω ((∏ b ∈ S, (X - C (node 1 Xr b))).comp (Tsub (ω ^ (2 * σ))))
      ((S.filter (fun b => e ∣ σ + b)).card : ℕ) := by
  rw [← coe_compRingHom_apply, map_prod, card_filter_eq_sum]
  exact wt_prod _ _ _ fun b hb => wt_factor hω he σ b (hS b hb)

/-- Division by the linear factors of `∏_{b ∈ S} (s − x_b)`. -/
theorem wt_of_mul_prod (σ : ℕ) (S : Finset ℕ) (hS : ∀ b ∈ S, 1 ≤ b) (Q : (RatFunc ℂ)[X]) (n : ℤ)
    (h : Wt ω (Q * (∏ b ∈ S, (X - C (node 1 Xr b))).comp (Tsub (ω ^ (2 * σ))))
      (n + (S.filter (fun b => e ∣ σ + b)).card)) : Wt ω Q n := by
  classical
  induction S using Finset.induction_on generalizing Q with
  | empty => simpa using h
  | insert a S ha ih =>
    apply ih (fun b hb => hS b (mem_insert_of_mem hb)) Q
    have hre : Q * ((X - C (node 1 Xr a)) * ∏ b ∈ S, (X - C (node 1 Xr b))).comp
        (Tsub (ω ^ (2 * σ))) = (Q * (∏ b ∈ S, (X - C (node 1 Xr b))).comp (Tsub (ω ^ (2 * σ)))) *
          (C (RatFunc.C (ω ^ (2 * σ)) - node 1 Xr a) + C (RatFunc.C (ω ^ (2 * σ))) * X) := by
      rw [mul_comp, factor_comp]; ring
    rw [prod_insert ha, hre, filter_insert] at h
    have ha1 := hS a (mem_insert_self a S)
    by_cases hcl : e ∣ σ + a
    · simp only [hcl, ↓reduceIte] at h
      rw [card_insert_of_notMem (fun hm => ha (mem_filter.mp hm).1)] at h
      have h' : Wt ω (Q * (∏ b ∈ S, (X - C (node 1 Xr b))).comp (Tsub (ω ^ (2 * σ))) *
          (C (RatFunc.C (ω ^ (2 * σ)) - node 1 Xr a) + C (RatFunc.C (ω ^ (2 * σ))) * X))
          ((n + ((S.filter (fun b => e ∣ σ + b)).card : ℤ)) + ((1 : ℕ) : ℤ)) := by
        convert h using 1; push_cast; ring
      exact wt_of_mul_linear (δ := 1) le_rfl (point_simple hω he σ a ha1 hcl).2
        (point_ne_zero hω he σ a ha1) (C_mem_regularAt ω _) h'
    · simp only [hcl, ↓reduceIte] at h
      have h' : Wt ω (Q * (∏ b ∈ S, (X - C (node 1 Xr b))).comp (Tsub (ω ^ (2 * σ))) *
          (C (RatFunc.C (ω ^ (2 * σ)) - node 1 Xr a) + C (RatFunc.C (ω ^ (2 * σ))) * X))
          ((n + ((S.filter (fun b => e ∣ σ + b)).card : ℤ)) + ((0 : ℕ) : ℤ)) := by
        rw [Nat.cast_zero, add_zero]; exact h
      have hu : uniformizer ω ^ (0 : ℕ) / (RatFunc.C (ω ^ (2 * σ)) - node 1 Xr a) ∈
          regularAt ω := by
        rw [pow_zero, one_div]; exact point_unit hω σ a hcl
      exact wt_of_mul_linear (δ := 0) (by norm_num) hu
        (point_ne_zero hω he σ a ha1) (C_mem_regularAt ω _) h'

/-! ### Node collisions -/

theorem cl_node (a b : ℕ) : e ∣ a * (e - 1) + b ↔ ω ^ (2 * a) = ω ^ (2 * b) := by
  have hω0 := ne_zero_e hω he
  rw [← pow_two_eq_one_iff hω, mul_add, pow_add]
  have hu : ω ^ (2 * (a * (e - 1))) * ω ^ (2 * a) = 1 := by
    rw [← pow_add]
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [show 2 * (a * (e' + 1 - 1)) + 2 * a = 2 * (e' + 1) * a by
      simp only [Nat.add_sub_cancel]; ring, pow_mul, hω.pow_eq_one, one_pow]
  have hne : ω ^ (2 * a) ≠ 0 := pow_ne_zero _ hω0
  have hinv : ω ^ (2 * (a * (e - 1))) = (ω ^ (2 * a))⁻¹ := eq_inv_of_mul_eq_one_left hu
  rw [hinv, inv_mul_eq_one₀ hne, eq_comm]

theorem vge_G_eval (n a : ℕ) :
    VGe ω ((G n).eval (node 1 Xr a)) (cnt e (a * (e - 1)) n) := by
  have hω0 := ne_zero_e hω he
  rw [G, eval_prod, cnt, card_filter_eq_sum]
  apply vge_prod
  intro b _
  simp only [eval_sub, eval_X, eval_C]
  split_ifs with hcl
  · apply (vge_one_iff _).2
    apply node_diff_div_uniformizer_mem (Or.inl rfl) ω hω0
    simp only [wpar, Int.cast_one, one_mul, ← pow_mul]
    exact (cl_node hω he a b).mp hcl
  · exact vge_of_mem ((regularAt ω).sub_mem (node_mem_regularAt (Or.inl rfl) ω hω0 a)
      (node_mem_regularAt (Or.inl rfl) ω hω0 b))

theorem collision_le (K a : ℕ) (ha : a ∈ Icc 1 K) :
    (collisionCount 1 ω K a : ℤ) ≤ cnt e (a * (e - 1)) K - 1 := by
  classical
  have hsub : (((Icc 1 K).erase a).filter fun b => (wpar 1 ω) ^ a = (wpar 1 ω) ^ b) ⊆
      ((Icc 1 K).filter fun b => e ∣ a * (e - 1) + b).erase a := by
    intro b hb
    simp only [mem_filter, mem_erase] at hb ⊢
    refine ⟨hb.1.1, hb.1.2, (cl_node hω he a b).mpr ?_⟩
    have := hb.2
    simp only [wpar, Int.cast_one, one_mul, ← pow_mul] at this
    exact this
  have hmem : a ∈ (Icc 1 K).filter fun b => e ∣ a * (e - 1) + b :=
    mem_filter.mpr ⟨ha, (cl_node hω he a a).mpr rfl⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem hmem] at h1
  have h2 : 0 < ((Icc 1 K).filter fun b => e ∣ a * (e - 1) + b).card := card_pos.mpr ⟨a, hmem⟩
  have h3 : collisionCount 1 ω K a ≤
      ((Icc 1 K).filter fun b => e ∣ a * (e - 1) + b).card - 1 := by
    unfold collisionCount
    convert h1 using 2
  unfold cnt
  omega

/-- [P] Lemma 4.3(1): the residue at a node. -/
theorem vge_residue (K i j a : ℕ) (ha : a ∈ Icc 1 K) :
    VGe ω ((G i * G j).eval (node 1 Xr a) / (derivative (F 1 Xr K)).eval (node 1 Xr a))
      (cnt e (a * (e - 1)) i + cnt e (a * (e - 1)) j - cnt e (a * (e - 1)) K + 1) := by
  have hω0 := ne_zero_e hω he
  have hD := (vge_inv_iff _ _).2 (uniformizer_pow_div_derivative_mem (Or.inl rfl) ω hω0 K a ha)
  rw [eval_mul, div_eq_mul_inv]
  exact vge_mul' (vge_mul (vge_G_eval hω he i a) (vge_G_eval hω he j a)) hD
    (by have := collision_le hω he K a ha; omega)

end LucasB.Even
