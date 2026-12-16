module

public import HigherLucas.Peaks

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Real Polynomial

variable {b : ℝ}

lemma change_bound (h : Base b) (a : ℤ) :
    Limits (changeAt (b^a)) (-(a:ℝ)*log b + log 2) := by
  rw [changeAt,←zpow_neg,←Int.cast_neg]
  exact (Limits.unit_pow h.pos _).mul (by
    simpa using Limits.one.sub Limits.var (le_refl (0:ℝ)) le_rfl)

lemma linear_bound (h : Base b) (a u : ℤ) :
    Limits ((linear (b^u)).comp (changeAt (b^a)))
      (2*log 2 + max 0 ((u:ℝ)-a)*log b) := by
  rw [linear,sub_comp,one_comp,mul_comp,C_comp,X_comp]
  have hp := log_pos h.lt
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have h₀ : 0 ≤ max 0 ((u:ℝ)-a)*log b := mul_nonneg (le_max_left _ _) hp.le
  have h₁ := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) ((u:ℝ)-a)) hp.le
  exact (Limits.one.sub ((Limits.unit_pow h.pos u).mul (change_bound h a))
    (z:=log 2 + max 0 ((u:ℝ)-a)*log b) (by linarith) (by linarith)).mono (by linarith)

lemma pair_bound (h : Base b) (a : ℤ) (j : ℕ) :
    Limits ((zeroPair b j).comp (changeAt (b^a))) (4*log 2 + peak a j*log b) := by
  have H := (linear_bound h a ↑(2*(j+1):ℕ)).mul (linear_bound h a (-↑(2*(j+1):ℕ)))
  rw [zpow_neg,zpow_natCast,←inv_pow] at H
  push_cast at H
  rw [zeroPair,mul_comp]
  exact H.mono (by unfold peak; apply le_of_eq; simp only [neg_mul]; ring_nf)

lemma first_bound (h : Base b) (a : ℤ) :
    Limits (((1-X^2) : ℝ[X]).comp (changeAt (b^a)))
      (3*log 2 + max 0 (-2*(a:ℝ))*log b) := by
  rw [sub_comp,one_comp,pow_comp,X_comp]
  have hp := log_pos h.lt
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have h₀ : 0 ≤ max 0 (-2*(a:ℝ))*log b := mul_nonneg (le_max_left _ _) hp.le
  have h₁ := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (-2*(a:ℝ))) hp.le
  exact (Limits.one.sub ((change_bound h a).pow 2) (z:=2*log 2+max 0 (-2*(a:ℝ))*log b)
    (by linarith) (by push_cast; linarith)).mono (by linarith)

lemma top_bound (h : Base b) (k A r i : ℕ) :
    Limits ((topPoly b k A r).comp (changeAt (node b k i)))
      (exponent k A r i*log b + (k*A+3+8*k*r:ℝ)*log 2) := by
  simp only [topPoly,mul_comp,pow_comp,X_comp,Polynomial.prod_comp,node]
  have H := (((change_bound h (axis k i)).pow (degreeShift k A r)).mul
    (first_bound h (axis k i))).mul (Limits.prod (range (2*k*r)) _ _
    (fun j _ ↦ pair_bound h (axis k i) j))
  refine H.mono ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← Finset.sum_mul,exponent]
  have he : (degreeShift k A r : ℝ) ≤ (k:ℝ)*A := by
    exact_mod_cast (show degreeShift k A r ≤ k*A by unfold degreeShift; omega)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right he (log_pos (by norm_num : (1:ℝ)<2)).le]

end HigherLucas
