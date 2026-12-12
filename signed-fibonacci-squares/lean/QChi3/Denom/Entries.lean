module

public import QChi3.Denom.LocalEntries

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

/-!
# Structure of the Gram entries in the adapted basis

The entry `L_X(φψ/F)` is `C(L(φψ div F)) − Σ_a C(ρ_a)(X − C S_{3a})`; the residue
`ρ_a = (φψ)(r_a)/(r_a F'(r_a))` vanishes unless `φ = N_{c,j}`, `ψ = N_{c,k}` and `a ∈ I_c`
(paper `s6_cyclo.tex`, Lemma `lem:entries`). New file.
-/

open Polynomial Finset
open QZeta3.Generic (regularAt uniformizer)

namespace QChi3.Denom

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

theorem mul_coeff_mem (R : Subring 𝕜) (f g : 𝕜[X]) (hf : ∀ i, f.coeff i ∈ R)
    (hg : ∀ i, g.coeff i ∈ R) (i : ℕ) : (f * g).coeff i ∈ R :=
  (QZeta3.Generic.coeff_mem_iff_lifts R _).mpr ((Polynomial.liftsRing R.subtype).mul_mem
    ((QZeta3.Generic.coeff_mem_iff_lifts R _).mp hf)
    ((QZeta3.Generic.coeff_mem_iff_lifts R _).mp hg)) i

/-- The residue coefficient `f(r_a)/(r_a F'(r_a))`. -/
noncomputable def rho (M : ℕ) (f : (RatFunc 𝕜)[X]) (a : ℕ) : RatFunc 𝕜 :=
  f.eval ((RatFunc.X : RatFunc 𝕜) ^ (3 * a)) /
    ((RatFunc.X : RatFunc 𝕜) ^ (3 * a) *
      (derivative (F (RatFunc.X : RatFunc 𝕜) M)).eval (RatFunc.X ^ (3 * a)))

theorem momentPolynomial_eq (M : ℕ) (f : (RatFunc 𝕜)[X]) :
    momentPolynomial (RatFunc.X : RatFunc 𝕜) M f =
      C (Lpoly RatFunc.X (f /ₘ F RatFunc.X M)) -
        ∑ a ∈ Icc 1 M, C (rho M f a) * (X - C (S RatFunc.X (3 * a))) := rfl

theorem bas_inl (t : 𝕜) (K M e : ℕ) (c : Fin e) (j : Fin (csize M e c)) :
    bas t K M e (Sum.inl ⟨c, j⟩) = cplx t M e c * topf t M e c j := rfl

theorem bas_inr (t : 𝕜) (K M e : ℕ) (i : Fin (K - M)) :
    bas t K M e (Sum.inr i) = X ^ i.val * Fp t M e := rfl

/-- At a node of cluster `c'`, the product of two basis polynomials vanishes unless both
belong to the cluster `c'`. -/
theorem eval_bas_mul_cases {e : ℕ} {K M : ℕ} (x y : BIdx K M e) (c' : Fin e) (i' : ℕ)
    (hi' : i' < csize M e c') :
    (bas (RatFunc.X : RatFunc 𝕜) K M e x * bas RatFunc.X K M e y).eval
        (RatFunc.X ^ (3 * node e c' i')) = 0 ∨
      ∃ j k : Fin (csize M e c'), x = Sum.inl ⟨c', j⟩ ∧ y = Sum.inl ⟨c', k⟩ := by
  rcases x with ⟨c, j⟩ | ix
  · rcases y with ⟨c'', k⟩ | iy
    · by_cases hc : c' = c
      · subst hc
        by_cases hc'' : c' = c''
        · subst hc''
          exact Or.inr ⟨j, k, rfl, rfl⟩
        · left
          simp only [bas_inl, eval_mul, cplx_eval_node_ne (𝕜 := 𝕜) M e c'' c' hc'' i' hi',
            mul_zero, zero_mul]
      · left
        simp only [bas_inl, eval_mul, cplx_eval_node_ne (𝕜 := 𝕜) M e c c' hc i' hi',
          mul_zero, zero_mul]
    · left
      simp only [bas_inr, eval_mul, Fp_eval_node (𝕜 := 𝕜) M e c' i' hi', mul_zero, zero_mul]
  · left
    simp only [bas_inr, eval_mul, Fp_eval_node (𝕜 := 𝕜) M e c' i' hi', mul_zero, zero_mul]

theorem csize_pos_rep {M e c : ℕ} (he : 0 < e) (h : 0 < csize M e c) : c + 1 ≤ M := by
  by_contra hc
  rw [csize_eq_zero he (by omega)] at h
  omega

end QChi3.Denom
