module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
/-
Adapted from LucasU (telaviv/lucas-zeta3-irrationality) LucasU/Denom/NewtonLocal.lean (`local_bound_cluster`) and
LucasU/Denom/Clusters.lean (`sum_weights`).
(Those files: generalised from FibZeta/Denom/NewtonLocal.lean and Clusters.lean.)
Change: the weights are raised so that every row weight is `≥ 1` (paper weights
`−u_{r,j} = max(1/2, w_j)`), which removes the rank argument; the cost becomes `c̃(m)`/`c̃′(m)`.
-/
public import LucasInd.Denom.NewtonLocal
public import LucasB.Odd.Basis
public import LucasB.Defs

@[expose] public section

/-!
# The cap `B_ζ` at roots of odd order `3 ≤ d ≤ K` ([P] Theorem 5.1)

Cluster basis `N_{r,j}` (`LucasInd.Denom.newtonBasis`), with the paper's half-integer weights
`−u_{r,j} = max(1/2, (m+2)/2 − j)`, except `−u_{r,m−1} = 1/2` for `r ≠ 0` (the paper's `r < d`).
Integer form: row weight `⌈−u⌉ = max 1 (wRow)`, column weight `⌊−u⌋ = wCol`, where `wRow`, `wCol`
are the integer weights of `LucasU` (the case `w_j = max(0, ·)`). Then

* every row weight is `≥ 1`, so the polynomial part (with the `J`-term) is regular after scaling
  (`local_bound_of_basis_noRank`);
* the new weights dominate the old ones, so the pole parts are regular by `LucasU`'s
  `newton_term_mem`;
* `∑_j (⌈−u_j⌉ + ⌊−u_j⌋) = ∑_j −2u_j = c̃′(m)` (`r = 0`) resp. `c̃(m)` (`r ≠ 0`)
  (`sum_weightsB`), and the total over the clusters is `Bsum K d`.
-/

open Polynomial Finset

namespace LucasB.Odd

open LucasInd LucasInd.Denom

variable (c₃ c₁ : ℤ)

/-- Row weight `⌈−u_{r,j}⌉ = max(1, ⌈w_j⌉)`; the column weight is `⌊−u_{r,j}⌋ = wCol`. -/
def wRowB (K e r j : ℕ) : ℕ := max 1 (wRow K e r j)

theorem wRow_le_wRowB (K e r j : ℕ) : wRow K e r j ≤ wRowB K e r j := le_max_right _ _

theorem one_le_wRowB (K e r j : ℕ) : 1 ≤ wRowB K e r j := le_max_left _ _

theorem weightB_cost (m j : ℕ) :
    max 1 ((m + 3) / 2 - j) + ((m + 2) / 2 - j) = max 1 (m + 2 - 2 * j) := by
  simp only [max_def]
  split_ifs <;> omega

theorem sum_weightsB {K e r : ℕ} :
    ∑ j ∈ range (clMult K e r), (wRowB K e r j + wCol K e r j) =
      if r = 0 then cT' (clMult K e r) else cT (clMult K e r) := by
  have hm0 : 0 < clMult K e r := clMult_pos
  unfold wRowB wRow wCol
  generalize clMult K e r = m at hm0 ⊢
  split_ifs with hr
  · unfold cT'
    apply sum_congr rfl
    intro j _
    simp only [hr, ne_eq, not_true_eq_false, false_and, ite_false]
    exact weightB_cost m j
  · unfold cT
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [sum_range_succ, Nat.add_sub_cancel]
    have hlast : max 1 (if r ≠ 0 ∧ n + 1 = n + 1 then 0 else (n + 1 + 3) / 2 - n) +
        (if r ≠ 0 ∧ n + 1 = n + 1 then 0 else (n + 1 + 2) / 2 - n) = 1 := by simp [hr]
    rw [hlast]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hne : ¬ (r ≠ 0 ∧ j + 1 = n + 1) := by omega
    rw [if_neg hne, if_neg hne, weightB_cost]

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {ε : ℤ}

local notation "Xr" => (RatFunc.X : RatFunc 𝕜)

omit [CharZero 𝕜] in
theorem coeff_C_uniformizer_pow_mono (ω : 𝕜) {a b : ℕ} (hab : a ≤ b) (Y : RatFunc 𝕜)
    (p : (RatFunc 𝕜)[X]) (n : ℕ) (h : (C (uniformizer ω ^ a * Y) * p).coeff n ∈ regularAt ω) :
    (C (uniformizer ω ^ b * Y) * p).coeff n ∈ regularAt ω := by
  rw [coeff_C_mul, mul_assoc] at h ⊢
  exact uniformizer_pow_mul_mem_of_le ω _ hab h

/-- **The cluster bound with the raised weights** (no rank term). -/
theorem local_bound_clusterB (hε : ε = 1 ∨ ε = -1) (ω : 𝕜) (hω0 : ω ≠ 0) {K e : ℕ} (he : 1 ≤ e)
    (heK : e ≤ K) (horder : orderOf (wpar ε ω) = e) (i : ℕ) :
    uniformizer ω ^ (∑ r ∈ range e, if r = 0 then cT' (clMult K e r) else cT (clMult K e r)) *
      (Delta ε 1 c₃ c₁ Xr K).coeff i ∈ regularAt ω := by
  let ι := (cEquiv he heK).symm
  let rw' : Fin K → ℕ := fun i => wRowB K e (ι i).1.val (ι i).2.val
  let cw' : Fin K → ℕ := fun i => wCol K e (ι i).1.val (ι i).2.val
  have h := local_bound_of_basis_noRank c₃ c₁ hε ω hω0 K (newtonBasis ε he heK)
    (newtonBasis_coeff_mem hε he heK ω hω0) (newtonBasis_natDegree he heK)
    (newton_det_ne_zero hε he heK ω hω0 horder) (newton_det_inv_mem hε he heK ω hω0 horder)
    rw' cw' (fun i j => (one_le_wRowB _ _ _ _).trans (Nat.le_add_right _ _))
    (fun i i' => by
      apply (coeff_mem_iff_lifts (regularAt ω) _).mp
      intro n
      unfold properPart
      rw [Finset.mul_sum, finsetSum_coeff]
      apply (regularAt ω).sum_mem
      intro a ha
      rw [← mul_assoc, ← map_mul]
      apply coeff_C_uniformizer_pow_mono ω (Nat.add_le_add_right (wRow_le_wRowB _ _ _ _) _)
      exact newton_term_mem hε ω hω0 he heK horder (ι i).1 (ι i').1 (ι i).2 (ι i').2 a ha n)
    i
  have hsum : (∑ i, rw' i) + (∑ i, cw' i) =
      ∑ r ∈ range e, if r = 0 then cT' (clMult K e r) else cT (clMult K e r) := by
    rw [← Finset.sum_add_distrib]
    have he' := (cEquiv he heK).symm.sum_comp (fun x : CIdx K e =>
      wRowB K e x.1.val x.2.val + wCol K e x.1.val x.2.val)
    simp only [rw', cw', ι]
    rw [he', Fintype.sum_sigma]
    rw [Fin.sum_univ_eq_sum_range (fun r => ∑ j : Fin (clMult K e r),
      (wRowB K e r j.val + wCol K e r j.val)) e]
    apply sum_congr rfl
    intro r _
    rw [Fin.sum_univ_eq_sum_range (fun j => wRowB K e r j + wCol K e r j) (clMult K e r)]
    exact sum_weightsB
  rw [hsum] at h
  exact h

theorem sum_cost_eq_Bsum {K d : ℕ} (hd : 1 ≤ d) (hdK : d ≤ K) :
    (∑ r ∈ range d, if r = 0 then cT' (clMult K d r) else cT (clMult K d r)) = Bsum K d := by
  have hrange : range d = insert 0 (Icc 1 (d - 1)) := by
    ext r; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hrange, sum_insert (by simp), if_pos rfl, Bsum, clusterSize_self hd hdK, add_comm]
  congr 1
  apply sum_congr rfl
  intro r hr
  have hr' := mem_Icc.mp hr
  rw [if_neg (by omega), clusterSize_eq hd hdK (by omega)]

/-- **The cap `B_ζ`** ([P] Theorem 5.1) at a primitive root of odd order `3 ≤ d ≤ K`. -/
theorem odd_cap (K i d : ℕ) (hd : 3 ≤ d) (hdodd : d % 2 = 1) (hdK : d ≤ K) (ω : ℂ)
    (hω : IsPrimitiveRoot ω d) :
    uniformizer ω ^ Bsum K d * (Delta 1 1 c₃ c₁ (RatFunc.X : RatFunc ℂ) K).coeff i ∈ regularAt ω := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  have hcop : Nat.Coprime 2 d := by
    rw [Nat.coprime_comm, Nat.coprime_two_right]
    exact Nat.odd_iff.mpr hdodd
  have horder : orderOf (wpar 1 ω) = d := by
    have h2 := hω.pow_of_coprime 2 hcop
    rw [h2.eq_orderOf]
    simp [wpar]
  rw [← sum_cost_eq_Bsum (by omega) hdK]
  exact local_bound_clusterB c₃ c₁ (Or.inl rfl) ω hω0 (by omega) hdK horder i

end LucasB.Odd
