module

public import FormPrimes.Power.Gram

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset Sieve
open scoped Classical

def bias (P : Finset ℕ) (x : Tone) : ℝ := ‖∑ p ∈ P, x.atNat p‖ / P.card

theorem bias_nn (P : Finset ℕ) (x : Tone) : 0 ≤ bias P x := by unfold bias; positivity

theorem bias_le (P : Finset ℕ) (x : Tone) : bias P x ≤ 1 := by
  by_cases h : P.Nonempty
  · have ht := card_pos.mpr h
    rw [bias,div_le_iff₀ (by positivity),one_mul]
    refine (norm_sum_le ..).trans ((sum_le_sum fun p _ =>
      show ‖x.atNat p‖ ≤ 1 from DirichletCharacter.norm_le_one _ _).trans ?_)
    simp
  simp [bias,not_nonempty_iff_eq_empty.mp h]

namespace Sieve.Majorant
variable {R W : ℕ} {U V F : ℝ} {I : Finset Tone} {P : Finset ℕ}

theorem prime_dual (D : Majorant R W U V) (hV : 0 ≤ V)
    (hI : ∀ x ∈ I, (x.level:ℝ) ≤ F) (c : Tone → ℂ)
    (hp : ∀ p ∈ P, p.Prime ∧ W < p ∧ p < R) :
    ‖∑ p ∈ P, combo I c p‖^2 ≤
      P.card*((U + I.card*(V*F^2)) * ∑ x ∈ I, ‖c x‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _).trans ?_
  have hh := sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℝ)) (fun p => ‖combo I c p‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (D.majorize hV hI c)) (by positivity))
  have ht : P ⊆ range R := fun p h => mem_range.mpr (hp p h).2.2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht fun p _ _ =>
    mul_nonneg (D.nn p) (sq_nonneg _))
  exact sum_le_sum fun p h =>
    le_mul_of_one_le_left (sq_nonneg _) (D.high p (hp p h).1 (hp p h).2.1)

theorem prime_bessel (D : Majorant R W U V) (hV : 0 ≤ V)
    (hI : ∀ x ∈ I, (x.level:ℝ) ≤ F) (hP : P.Nonempty)
    (hp : ∀ p ∈ P, p.Prime ∧ W < p ∧ p < R) (hu : 0 ≤ U) :
    ∑ x ∈ I, bias P x ^ 2 ≤ (U + I.card*(V*F^2)) / P.card := by
  let a (x : Tone) := ∑ p ∈ P, x.atNat p
  let B := ∑ x ∈ I, ‖a x‖^2
  let c (x : Tone) := star (a x)
  have hn : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have hv : ∑ p ∈ P, combo I c p = (B:ℂ) := by
    unfold B combo
    rw [sum_comm,Complex.ofReal_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum]
    change star (a x) * a x = _
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have he := D.prime_dual hV hI c hp
  rw [hv,Complex.norm_of_nonneg hn] at he
  simp only [c,norm_star] at he
  have ht : B ≤ P.card * (U + I.card*(V*F^2)) := by
    rcases hn.eq_or_lt with hh|hh
    · rw [← hh]; positivity
    exact le_of_mul_le_mul_right (by rw [mul_assoc,← sq]; exact he) hh
  have hn' : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr hP
  simp only [bias,div_pow,← sum_div]
  change B / _ ≤ _
  rw [sq,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hn').mpr (by rw [mul_comm];exact ht)) hn'.le

end Sieve.Majorant
end PowerClasses
