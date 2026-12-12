module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasB.Defs

@[expose] public section

/-!
# Reciprocity of cyclotomic polynomials, and `C_K(b)` against `C_K(1/b)`

`Φ_d(x) = x^{φ(d)} Φ_d(1/x)` for `d ≥ 2` (the primitive roots are closed under inversion and
`Φ_d(0) = 1`), and `Φ_1(x) = −x Φ_1(1/x)`.  Hence `C_K(b) = ±b^N C_K(1/b)` (`CKnew_recip`).
-/

open Polynomial Finset

namespace LucasB

theorem cyclotomic_recip_complex {d : ℕ} (hd : 1 < d) {x : ℂ} (hx : x ≠ 0) :
    x ^ d.totient * (cyclotomic d ℂ).eval x⁻¹ = (cyclotomic d ℂ).eval x := by
  have hd0 : 0 < d := by omega
  have hz : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / d)) d :=
    Complex.isPrimitiveRoot_exp d hd0.ne'
  have hprod := cyclotomic_eq_prod_X_sub_primitiveRoots hz
  set P := primitiveRoots d ℂ with hP
  have hcard : P.card = d.totient := hz.card_primitiveRoots
  have hmem : ∀ μ, μ ∈ P ↔ IsPrimitiveRoot μ d := fun μ => mem_primitiveRoots hd0
  have hne : ∀ μ ∈ P, μ ≠ 0 := fun μ hμ => ((hmem μ).1 hμ).ne_zero hd0.ne'
  have heval : ∀ y : ℂ, (cyclotomic d ℂ).eval y = ∏ μ ∈ P, (y - μ) := by
    intro y; rw [hprod, eval_prod]; simp
  -- `∏ (−μ) = Φ_d(0) = 1`
  have h0 : ∏ μ ∈ P, (-μ) = 1 := by
    have := heval 0
    rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℂ hd] at this
    simpa using this.symm
  -- inversion permutes the primitive roots
  have hinv : ∏ μ ∈ P, (x - μ⁻¹) = ∏ μ ∈ P, (x - μ) := by
    refine Finset.prod_nbij' (fun μ => μ⁻¹) (fun μ => μ⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ; exact (hmem _).2 ((hmem μ).1 hμ).inv
    · intro μ hμ; exact (hmem _).2 ((hmem μ).1 hμ).inv
    · intro μ _; simp
    · intro μ _; simp
    · intro μ _; simp
  rw [heval, heval, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  have hstep : ∀ μ ∈ P, x * (x⁻¹ - μ) = (-μ) * (x - μ⁻¹) := by
    intro μ hμ
    field_simp [hne μ hμ, hx]
    ring
  rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, h0, one_mul, hinv]

theorem cyclotomic_recip_rat {d : ℕ} (hd : 1 < d) {q : ℚ} (hq : q ≠ 0) :
    q ^ d.totient * aeval q⁻¹ (cyclotomic d ℤ) = aeval q (cyclotomic d ℤ) := by
  apply (Rat.castHom ℂ).injective
  have hc : ∀ y : ℚ, (Rat.castHom ℂ) (aeval y (cyclotomic d ℤ)) = (cyclotomic d ℂ).eval (y : ℂ) := by
    intro y
    rw [aeval_def, ← eval_map, map_cyclotomic, ← map_cyclotomic d (Rat.castHom ℂ), eval_map,
      show (y : ℂ) = Rat.castHom ℂ y from rfl, eval₂_hom]
  rw [map_mul, map_pow, hc, hc]
  simpa using cyclotomic_recip_complex hd (x := (q : ℂ)) (by exact_mod_cast hq)

theorem cyclotomic_one_recip_rat {q : ℚ} (hq : q ≠ 0) :
    aeval q (cyclotomic 1 ℤ) = -(q * aeval q⁻¹ (cyclotomic 1 ℤ)) := by
  simp [cyclotomic_one]
  field_simp
  ring

theorem prod_recip (S : Finset ℕ) (e : ℕ → ℕ) (f g : ℕ → ℚ) (B : ℚ)
    (h : ∀ d ∈ S, ∃ (n : ℕ) (s : ℚ), s ^ 2 = 1 ∧ f d = s * B ^ n * g d) :
    ∃ (N : ℕ) (s : ℚ), s ^ 2 = 1 ∧ ∏ d ∈ S, f d ^ e d = s * B ^ N * ∏ d ∈ S, g d ^ e d := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 1, by norm_num, by simp⟩
  | insert a S ha ih =>
    obtain ⟨N', s', hs', hS⟩ := ih (fun d hd => h d (Finset.mem_insert_of_mem hd))
    obtain ⟨n, s, hs, ha'⟩ := h a (Finset.mem_insert_self a S)
    refine ⟨n * e a + N', s ^ e a * s', ?_, ?_⟩
    · rw [mul_pow, ← pow_mul, mul_comm (e a) 2, pow_mul, hs, one_pow, one_mul, hs']
    · rw [Finset.prod_insert ha, Finset.prod_insert ha, hS, ha']
      rw [mul_pow, mul_pow, ← pow_mul, pow_add]
      ring

/-- `C_K(b) = s · b^N · C_K(1/b)` with `s = ±1`. -/
theorem CKnew_recip (b K : ℕ) (hb : 2 ≤ b) :
    ∃ (N : ℕ) (s : ℚ), s ^ 2 = 1 ∧
      aeval (b : ℚ) (CKnew K) = s * (b : ℚ) ^ N * aeval ((b : ℚ)⁻¹) (CKnew K) := by
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hloc : ∀ d ∈ Icc 1 (4 * K), ∃ (n : ℕ) (s : ℚ), s ^ 2 = 1 ∧
      aeval (b : ℚ) (cyclotomic d ℤ) = s * (b : ℚ) ^ n * aeval ((b : ℚ)⁻¹) (cyclotomic d ℤ) := by
    intro d hd
    rcases (show d = 1 ∨ 1 < d by have := (mem_Icc.mp hd).1; omega) with h1 | h1
    · subst h1
      refine ⟨1, -1, by norm_num, ?_⟩
      rw [cyclotomic_one_recip_rat hb0]; ring
    · refine ⟨d.totient, 1, by norm_num, ?_⟩
      rw [← cyclotomic_recip_rat h1 hb0]; ring
  unfold CKnew
  simp only [map_prod, map_pow]
  exact prod_recip _ (bNew K) (fun d => aeval (b : ℚ) (cyclotomic d ℤ))
    (fun d => aeval ((b : ℚ)⁻¹) (cyclotomic d ℤ)) (b : ℚ) hloc

end LucasB
