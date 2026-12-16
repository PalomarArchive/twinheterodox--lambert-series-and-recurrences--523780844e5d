module

public import HigherLucas.Grid

@[expose] public section
noncomputable section
namespace HigherLucas
open Polynomial Finset


variable {b z : ℝ} {k A r : ℕ}

lemma split_prod {M : Type*} [CommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∏ i ∈ range (2*k), f i = ∏ i ∈ range k, f (k-1-i) * f (k+i) := by
  rw [two_mul,prod_range_add, prod_mul_distrib]
  congr 1
  rw [← prod_range_reflect f k]

lemma split_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∑ i ∈ range (2*k), f i = ∑ i ∈ range k, (f (k-1-i) + f (k+i)) := by
  rw [two_mul,sum_range_add,sum_add_distrib]
  congr 1
  rw [← sum_range_reflect f k]

def quad (u z : ℝ) := (1-u⁻¹*z)*(1-u*z)

lemma bottom_eval (b z : ℝ) (k A : ℕ) :
    (bottomPoly b k A).eval z = ∏ i ∈ range k, quad (b^pole i) z ^ A := by
  rw [bottomPoly, poles, eval_prod, split_prod]
  refine prod_congr rfl fun i hi ↦ ?_
  rw [eval_pow,eval_pow,eval_linear,eval_linear,node,node,axis_right,
    axis_left (mem_range.mp hi),zpow_neg,←mul_pow]
  rfl

lemma top_eval (b z : ℝ) (k A r : ℕ) :
    (topPoly b k A r).eval z =
      z^degreeShift k A r * (1-z^2) * ∏ i ∈ range (2*k*r), quad (b^(2*(i+1))) z := by
  rw [topPoly, eval_mul,eval_mul,eval_pow,eval_X,eval_sub,eval_one,eval_pow,eval_X,eval_prod]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [zeroPair,eval_mul,eval_linear,eval_linear,inv_pow,quad,mul_comm]

lemma quad_inv {u : ℝ} (hu : u ≠ 0) (hz : z ≠ 0) : quad u z⁻¹ = quad u z / z^2 := by
  unfold quad
  field_simp
  ring

lemma bottom_inv (hb : b ≠ 0) (hz : z ≠ 0) (k A : ℕ) :
    (bottomPoly b k A).eval z⁻¹ = (bottomPoly b k A).eval z / z^(2*(k*A)) := by
  rw [bottom_eval,bottom_eval]
  simp_rw [quad_inv (zpow_ne_zero _ hb) hz,div_pow]
  rw [prod_div_distrib,prod_const,card_range,← pow_mul, ← pow_mul]
  rw [mul_comm A k]

lemma top_inv (hb : b ≠ 0) (hz : z ≠ 0) (hk : 2 ≤ k) (hr : 2*r < A) :
    (topPoly b k A r).eval z⁻¹ = -(topPoly b k A r).eval z / z^(2*(k*A)) := by
  rw [top_eval,top_eval]
  simp_rw [quad_inv (pow_ne_zero _ hb) hz]
  rw [prod_div_distrib,prod_const,card_range,inv_pow,inv_pow,
    show 2*(k*A) = degreeShift k A r + 2 + 2*(2*k*r) + degreeShift k A r by
      have := degreeShift_exact hk hr; omega, pow_add,pow_add,pow_add, pow_mul z 2 (2*k*r)]
  field_simp
  ring

theorem ratio_inv (hb : b ≠ 0) (hz : z ≠ 0) (hk : 2 ≤ k) (hr : 2*r < A) :
    ratio b k A r z⁻¹ = -ratio b k A r z := by
  rw [ratio,ratio,top_inv hb hz hk hr,bottom_inv hb hz,
    div_div_div_cancel_right₀ (pow_ne_zero _ hz),neg_div]

end HigherLucas
