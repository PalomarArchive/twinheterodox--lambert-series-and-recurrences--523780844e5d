module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import Mathlib

@[expose] public section

/-!
# Gauss-norm bounds for determinants of polynomial matrices over `ℚ`

For a prime `p`, `GBound p c P` says that every coefficient of `P ∈ ℚ[X]` has `p`-adic norm `≤ c`.
It is submultiplicative (`GBound.mul`, `GBound.prod`), so the Leibniz formula gives a coefficient
bound for a determinant from entrywise bounds of the form `ρ ^ e i j` (`det_coeff_le`).
-/

open Polynomial Finset

namespace LucasB.BAdic

variable {p : ℕ} [hp : Fact p.Prime]

/-- `padicNorm p` as a monoid-with-zero homomorphism (to rewrite products, powers, inverses). -/
noncomputable def pnHom (p : ℕ) [Fact p.Prime] : ℚ →*₀ ℚ := IsAbsoluteValue.abvHom (padicNorm p)

theorem pnHom_apply (q : ℚ) : pnHom p q = padicNorm p q := rfl

theorem pn_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    padicNorm p (∏ i ∈ s, f i) = ∏ i ∈ s, padicNorm p (f i) := by
  simp only [← pnHom_apply, map_prod]

theorem pn_pow (q : ℚ) (n : ℕ) : padicNorm p (q ^ n) = padicNorm p q ^ n := by
  simp only [← pnHom_apply, map_pow]

theorem pn_inv (q : ℚ) : padicNorm p q⁻¹ = (padicNorm p q)⁻¹ := by
  simp only [← pnHom_apply, map_inv₀]

theorem pn_intCast_le (z : ℤ) : padicNorm p (z : ℚ) ≤ 1 := padicNorm.of_int z

theorem pn_natCast_le (n : ℕ) : padicNorm p (n : ℚ) ≤ 1 := padicNorm.of_nat n

/-- `∏ ρ ^ e_i = ρ ^ (∑ e_i)` for `ρ ≠ 0`. -/
theorem prod_zpow_eq {ι : Type*} (s : Finset ι) (ρ : ℚ) (hρ : ρ ≠ 0) (e : ι → ℤ) :
    ∏ i ∈ s, ρ ^ e i = ρ ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ hρ]

/-- Every coefficient of `P` has `p`-adic norm at most `c`. -/
def GBound (p : ℕ) (c : ℚ) (P : ℚ[X]) : Prop := ∀ m, padicNorm p (P.coeff m) ≤ c

omit hp in
theorem GBound.one : GBound p 1 (1 : ℚ[X]) := by
  intro m
  rw [coeff_one]
  split_ifs <;> simp

theorem GBound.mul {c d : ℚ} {P Q : ℚ[X]} (hc : 0 ≤ c) (hd : 0 ≤ d) (hP : GBound p c P)
    (hQ : GBound p d Q) : GBound p (c * d) (P * Q) := by
  intro m
  rw [coeff_mul]
  refine padicNorm.sum_le' (fun x _ => ?_) (mul_nonneg hc hd)
  rw [padicNorm.mul]
  exact mul_le_mul (hP _) (hQ _) (padicNorm.nonneg _) hc

theorem GBound.prod {ι : Type*} (s : Finset ι) (c : ι → ℚ) (f : ι → ℚ[X]) (hc : ∀ i, 0 ≤ c i)
    (hf : ∀ i ∈ s, GBound p (c i) (f i)) : GBound p (∏ i ∈ s, c i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using GBound.one
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact GBound.mul (hc a) (prod_nonneg fun i _ => hc i) (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

/-- Leibniz bound: entrywise bounds `ρ ^ e i j` and `E ≤ ∑ e (σ i) i` for every permutation
give the coefficient bound `ρ ^ E` for the determinant (`0 < ρ ≤ 1`). -/
theorem det_coeff_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ[X]) {ρ : ℚ} (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) (e : Fin n → Fin n → ℤ) (E : ℤ)
    (hM : ∀ i j, GBound p (ρ ^ e i j) (M i j))
    (hE : ∀ σ : Equiv.Perm (Fin n), E ≤ ∑ i, e (σ i) i) : GBound p (ρ ^ E) M.det := by
  intro m
  rw [Matrix.det_apply', finsetSum_coeff]
  refine padicNorm.sum_le' (fun σ _ => ?_) (zpow_nonneg hρ0.le _)
  rw [show ((Equiv.Perm.sign σ : ℤ) : ℚ[X]) = C ((Equiv.Perm.sign σ : ℤ) : ℚ) from
    (map_intCast (C : ℚ →+* ℚ[X]) _).symm, coeff_C_mul, padicNorm.mul]
  have hs : padicNorm p ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hs, one_mul]
  have hprod := GBound.prod (p := p) univ (fun i => ρ ^ e (σ i) i) (fun i => M (σ i) i)
    (fun i => zpow_nonneg hρ0.le _) (fun i _ => hM (σ i) i) m
  rw [prod_zpow_eq univ ρ hρ0.ne'] at hprod
  exact hprod.trans (zpow_le_zpow_right_of_le_one₀ hρ0 hρ1 (hE σ))

end LucasB.BAdic
