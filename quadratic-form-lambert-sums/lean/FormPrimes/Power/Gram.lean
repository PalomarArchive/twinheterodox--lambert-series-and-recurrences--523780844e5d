module

public import FormPrimes.Power.PrimeMajorant

@[expose] public section
noncomputable section
namespace PowerClasses.Sieve.Majorant
open Finset
open scoped Classical

variable {R W : ℕ} {U V F : ℝ} {I : Finset Tone} (D : Majorant R W U V)

def gram (x y : Tone) :=
  ∑ n ∈ range R, (D.w n:ℂ) * (x.atNat n * star (y.atNat n))

theorem gram_le (hV : 0 ≤ V) (x y : Tone) (hx : (x.level:ℝ) ≤ F) (hy : (y.level:ℝ) ≤ F) :
    ‖D.gram x y‖ ≤ (if x = y then U else 0) + V*F^2 := by
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl]
    refine le_trans (norm_sum_le ..) (le_trans ?_ (D.total.trans (le_add_of_nonneg_right (by positivity))))
    apply sum_le_sum
    intro n _
    rw [norm_mul,norm_mul,norm_star,Complex.norm_of_nonneg (D.nn n)]
    have ha : ‖x.atNat n‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    exact mul_le_of_le_one_right (D.nn n) ((mul_le_of_le_one_right (norm_nonneg _) ha).trans ha)
  rw [ite_eq_right h,zero_add]
  have hh := D.cancel (by positivity) (Tone.cross x y h R) 1 (by decide)
  rw [sq]
  refine le_trans ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul hx hy (by positivity)
      ((Nat.cast_nonneg _).trans hx)) hV)
  simpa only [gram,one_dvd,filter_true] using hh

def combo (I : Finset Tone) (c : Tone → ℂ) (n : ℕ) :=
  ∑ x ∈ I, c x * x.atNat n

theorem gram_eq (I : Finset Tone) (c : Tone → ℂ) :
    ((∑ n ∈ range R, D.w n * ‖combo I c n‖^2 : ℝ) : ℂ) =
    ∑ x ∈ I, ∑ y ∈ I, (c x * star (c y)) * D.gram x y := by
  have he (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z * star z := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,he,combo,star_sum,star_mul,
    sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [gram,mul_sum]
  exact sum_congr rfl fun n _ => by ring

theorem majorize (hV : 0 ≤ V) (hI : ∀ x ∈ I, (x.level:ℝ) ≤ F) (c : Tone → ℂ) :
    ∑ n ∈ range R, D.w n * ‖combo I c n‖^2 ≤
      (U + I.card*(V*F^2)) * ∑ x ∈ I, ‖c x‖^2 := by
  have he (x) (hx : x ∈ I) (y) (hy : y ∈ I) :
      ‖c x * star (c y) * D.gram x y‖ ≤ (if x = y then U * ‖c x‖^2 else 0) +
        (V*F^2/2 * ‖c x‖^2 + V*F^2/2 * ‖c y‖^2) := by
    rw [norm_mul,norm_mul,norm_star]
    refine le_trans (mul_le_mul_of_nonneg_left (D.gram_le hV x y (hI _ hx) (hI _ hy))
      (by positivity)) ?_
    by_cases h : x = y
    · subst y; rw [ite_eq_left rfl,ite_eq_left rfl]; exact le_of_eq (by ring)
    rw [ite_eq_right h,ite_eq_right h]
    nlinarith only [mul_nonneg (show 0 ≤ V*F^2 by positivity) (sq_nonneg (‖c x‖-‖c y‖))]
  have hh : 0 ≤ ∑ n ∈ range R, D.w n * ‖combo I c n‖^2 :=
    sum_nonneg fun n _ => mul_nonneg (D.nn _) (sq_nonneg _)
  rw [← Complex.norm_of_nonneg hh,D.gram_eq]
  refine (norm_sum_le ..).trans ((sum_le_sum fun x hx =>
    (norm_sum_le ..).trans (sum_le_sum (he x hx))).trans ?_)
  have ht (x) (hx : x ∈ I) :
      (∑ y ∈ I, if x = y then U*‖c x‖^2 else 0) = U*‖c x‖^2 := sum_ite_eq_of_mem _ _ _ hx
  simp only [sum_add_distrib]
  rw [sum_congr rfl ht]
  simp only [sum_const,nsmul_eq_mul,← mul_sum]
  exact le_of_eq (by ring)

end PowerClasses.Sieve.Majorant
