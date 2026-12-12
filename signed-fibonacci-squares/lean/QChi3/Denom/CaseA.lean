module

public import QChi3.Denom.Entries

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

/-!
# Case A: `3 ∤ d`

Every moment is regular, tails have poles of order at most two and are regular for
`3a < d`. Row and column weights `⌈γ/2⌉`, `⌊γ/2⌋` with the weights `γ_{l,j}` of [P] §5
(including the exception rows) clear every entry, so the determinant has pole order at most
`Σ γ = Ebar` ([P] §5 case A; paper `s6_cyclo.tex`, proof of Proposition `prop:local` in
case A, with singleton clusters for `d ≥ M`). New file; the determinant step uses
uplift-universal's `QZeta3.det_weighted_mem_subring` (Apache-2.0).
-/

open Polynomial Finset
open QZeta3.Generic (regularAt uniformizer uniformizer_mem base_mem_regularAt)

namespace QChi3.Denom

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- Case A weight of a basis index. -/
def wtA (d M : ℕ) {K : ℕ} : BIdx K M d → ℕ
  | Sum.inl p => wA d M p.1 p.2
  | Sum.inr _ => 0

theorem wA_eq {d M c j : ℕ} (hd : 0 < d) (hcM : c + 1 ≤ M) :
    wA d M c j = if 3 * (c + 1) < d ∧ j + 1 = csize M d c then 0 else csize M d c + 1 - 2 * j := by
  rw [csize_eq_clusterSize hd hcM]
  rfl

theorem caseA_same {ω : 𝕜} {d : ℕ} (hω : IsPrimitiveRoot ω d) (hd : 0 < d)
    (hd3 : d % 3 ≠ 0) {M : ℕ} (c : Fin d) {j k i : ℕ} (hj : j < csize M d c)
    (hk : k < csize M d c) (hi : i < csize M d c) (w n : ℕ)
    (hw : w = ((if 3 * (c.val + 1) < d ∧ j + 1 = csize M d c then 0
        else csize M d c + 1 - 2 * j) + 1) / 2 +
      (if 3 * (c.val + 1) < d ∧ k + 1 = csize M d c then 0 else csize M d c + 1 - 2 * k) / 2) :
    uniformizer ω ^ w * (C (rho M (cplx (RatFunc.X : RatFunc 𝕜) M d c * topf RatFunc.X M d c j *
      (cplx RatFunc.X M d c * topf RatFunc.X M d c k)) (node d c i)) *
        (X - C (S RatFunc.X (3 * node d c i)))).coeff n ∈ regularAt ω := by
  have hω0 : ω ≠ 0 := (hω.isUnit (by omega)).ne_zero
  have hη : IsPrimitiveRoot (ω ^ 3) d :=
    hω.pow_of_coprime 3 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega))
  by_cases htop : csize M d c - j ≤ i ∨ csize M d c - k ≤ i
  · have h0 : (cplx (RatFunc.X : RatFunc 𝕜) M d c * topf RatFunc.X M d c j *
        (cplx RatFunc.X M d c * topf RatFunc.X M d c k)).eval
          (RatFunc.X ^ (3 * node d c i)) = 0 := by
      rcases htop with h | h
      · simp only [eval_mul, topf_eval_top (𝕜 := 𝕜) M d c j i (mem_Ico.mpr ⟨h, hi⟩),
          mul_zero, zero_mul]
      · simp only [eval_mul, topf_eval_top (𝕜 := 𝕜) M d c k i (mem_Ico.mpr ⟨h, hi⟩),
          mul_zero, zero_mul]
    rw [rho, h0]
    simp
  push_neg at htop
  have hres (q : RatFunc 𝕜) (s : ℕ) (hq : uniformizer ω ^ s * q ∈ regularAt ω)
      (hb : csize M d c - 1 + s ≤ w + (j + k)) :
      uniformizer ω ^ w * rho M (cplx (RatFunc.X : RatFunc 𝕜) M d c * topf RatFunc.X M d c j *
        (cplx RatFunc.X M d c * topf RatFunc.X M d c k)) (node d c i) * q ∈ regularAt ω :=
    residue_term_mem hω0 hd hη M c hj hk hi q s w hq hb
  by_cases hex : 3 * (c.val + 1) < d ∧ (j + 1 = csize M d c ∨ k + 1 = csize M d c)
  · have hjk : csize M d c - 1 ≤ j + k := by rcases hex.2 with h | h <;> omega
    have hi0 : i = 0 := by rcases hex.2 with h | h <;> omega
    subst hi0
    have hS : S (RatFunc.X : RatFunc 𝕜) (3 * node d c 0) ∈ regularAt ω :=
      S_mem_caseA hω _ (by unfold node; omega)
    apply linear_term_coeff_mem ω w
    · exact hres 1 0 (by simp) (by omega)
    · exact hres _ 0 (by simpa using hS) (by omega)
  · have h1 : ¬ (3 * (c.val + 1) < d ∧ j + 1 = csize M d c) := fun h => hex ⟨h.1, Or.inl h.2⟩
    have h2 : ¬ (3 * (c.val + 1) < d ∧ k + 1 = csize M d c) := fun h => hex ⟨h.1, Or.inr h.2⟩
    rw [ite_eq_right h1, ite_eq_right h2] at hw
    apply linear_term_coeff_mem ω w
    · exact hres 1 0 (by simp) (by omega)
    · exact hres _ 2 (uniformizer_sq_mul_S_mem ω hω0 _) (by omega)

theorem caseA_entry_coeff {ω : 𝕜} {d : ℕ} (hω : IsPrimitiveRoot ω d) (hd : 0 < d)
    (hd3 : d % 3 ≠ 0) {K M : ℕ} (x y : BIdx K M d) (n : ℕ) :
    uniformizer ω ^ ((wtA d M x + 1) / 2 + wtA d M y / 2) *
      (momentPolynomial (RatFunc.X : RatFunc 𝕜) M
        (bas RatFunc.X K M d x * bas RatFunc.X K M d y)).coeff n ∈ regularAt ω := by
  have hfc : ∀ l, (bas (RatFunc.X : RatFunc 𝕜) K M d x * bas RatFunc.X K M d y).coeff l ∈
      regularAt ω := mul_coeff_mem _ _ _ (bas_coeff_mem ω K M d x) (bas_coeff_mem ω K M d y)
  rw [momentPolynomial_eq, coeff_sub, mul_sub]
  apply (regularAt ω).sub_mem
  · rw [coeff_C]
    split_ifs
    · exact (regularAt ω).mul_mem ((regularAt ω).pow_mem (uniformizer_mem ω) _)
        (Lpoly_mem_of ω _ (quotient_coeff_mem_subring _ _ (base_mem_regularAt ω) M _ hfc)
          (fun j _ => nu_mem_of_trin ω j (trin_ne_zero_caseA hω hd3 j)))
    · rw [mul_zero]; exact (regularAt ω).zero_mem
  rw [finsetSum_coeff, Finset.mul_sum, sum_Icc_eq_sum_clusters hd]
  apply (regularAt ω).sum_mem
  intro c' _
  apply (regularAt ω).sum_mem
  intro i' hi'
  have hi'' := mem_range.mp hi'
  rcases eval_bas_mul_cases (𝕜 := 𝕜) x y c' i' hi'' with h0 | ⟨j, k, rfl, rfl⟩
  · rw [rho, h0]
    simp
  have hcM : c'.val + 1 ≤ M := csize_pos_rep hd (by omega)
  rw [bas_inl, bas_inl]
  exact caseA_same hω hd hd3 c' j.isLt k.isLt hi'' _ n
    (by rw [show wtA d M (K := K) (Sum.inl ⟨c', j⟩) = wA d M c' j from rfl,
      show wtA d M (K := K) (Sum.inl ⟨c', k⟩) = wA d M c' k from rfl, wA_eq hd hcM, wA_eq hd hcM])

theorem sum_wtA {d K M : ℕ} (hd : 0 < d) (hd3 : d % 3 ≠ 0) :
    ∑ x : BIdx K M d, wtA d M x = Ebar K M d := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [wtA, sum_const_zero, add_zero]
  rw [← clusterCostA_eq (K := K) hd hd3]
  apply sum_congr rfl
  intro c _
  exact Fin.sum_univ_eq_sum_range (fun j => wA d M c j) _

/-- Proposition 5, case A. -/
theorem caseA_local {ω : 𝕜} {d : ℕ} (hω : IsPrimitiveRoot ω d) (hd : 0 < d) (hd3 : d % 3 ≠ 0)
    (K M i : ℕ) (hMK : M ≤ K) :
    uniformizer ω ^ Ebar K M d * (Delta (RatFunc.X : RatFunc 𝕜) K M).coeff i ∈ regularAt ω := by
  have hη : IsPrimitiveRoot (ω ^ 3) d :=
    hω.pow_of_coprime 3 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega))
  set eqv := basEquiv K M d hd hMK
  set G := Gbas (𝕜 := 𝕜) K M d hd hMK
  let r : Fin K → ℕ := fun l => (wtA d M (eqv.symm l) + 1) / 2
  let cw : Fin K → ℕ := fun l => wtA d M (eqv.symm l) / 2
  let T := Polynomial.liftsRing (regularAt ω).subtype
  have hentry : ∀ l l', C (uniformizer ω) ^ (r l + cw l') *
      unnormalizedGram (RatFunc.X : RatFunc 𝕜) K M G l l' ∈ T := by
    intro l l'
    apply (QZeta3.Generic.coeff_mem_iff_lifts _ _).mp
    intro n
    rw [← map_pow, coeff_C_mul]
    exact caseA_entry_coeff hω hd hd3 (eqv.symm l) (eqv.symm l') n
  have hdet := QZeta3.det_weighted_mem_subring T (C (uniformizer ω)) _ r cw hentry
  have hsum : (∑ l, r l) + (∑ l, cw l) = Ebar K M d := by
    rw [← sum_add_distrib]
    have h1 : ∀ l, r l + cw l = wtA d M (eqv.symm l) := fun l => by
      simp only [r, cw]; omega
    simp_rw [h1]
    rw [Equiv.sum_comp eqv.symm (fun x => wtA d M x), sum_wtA hd hd3]
  rw [hsum] at hdet
  apply Delta_coeff_mem_of_gram ω K M _ G (Gbas_natDegree_lt K M d hd hMK)
    (polynomialChange_Gbas_det_ne_zero hd hMK hη) (polynomialChange_Gbas_det_inv_mem hd hMK hη)
  · exact (regularAt ω).mul_mem ((regularAt ω).pow_mem
      ((regularAt ω).neg_mem (regularAt ω).one_mem) M)
      ((regularAt ω).pow_mem (base_mem_regularAt ω) _)
  · intro n
    have := (QZeta3.Generic.coeff_mem_iff_lifts _ _).mpr hdet n
    rwa [← map_pow, coeff_C_mul] at this

end QChi3.Denom
