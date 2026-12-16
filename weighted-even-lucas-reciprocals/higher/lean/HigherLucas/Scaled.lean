module

public import HigherLucas.Reflect
public import HigherLucas.PoleClear

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Polynomial


def Scaled (b : ℝ) (k : ℕ) (P Q : ℝ[X]) :=
  ∀ d : ℕ, IntegralPair b (upper b k ^ d * P.coeff d) (upper b⁻¹ k ^ d * Q.coeff d)

variable {b x y : ℝ} {k : ℕ} {P Q F G : ℝ[X]}

lemma scaled_C (k : ℕ) (h : IntegralPair b x y) : Scaled b k (C x) (C y) := by
  intro i
  cases i with
  | zero => simpa
  | succ i => simpa using (paired_zero (b:=b))

lemma scaled_one : Scaled b k 1 1 := by simpa using scaled_C k (paired_one (b:=b))
lemma scaled_zero : Scaled b k 0 0 := by simpa using scaled_C k (paired_zero (b:=b))

lemma scaled_linear (p : IntegralPair b (upper b k*x) (upper b⁻¹ k*y)) :
    Scaled b k (C x * X) (C y * X) := by
  intro i
  by_cases h : i=1
  · simpa [h]
  · simpa [coeff_X,Ne.symm h] using (paired_zero (b:=b))

lemma scaled_X (h : Base b) (k : ℕ) : Scaled b k X X := by
  simpa using scaled_linear (x:=1) (y:=1) (k:=k) (b:=b) (by simpa using h.upper k)

lemma Scaled.sub (p : Scaled b k P Q) (f : Scaled b k F G) :
    Scaled b k (P-F) (Q-G) := by
  intro d
  rw [coeff_sub,coeff_sub,mul_sub,mul_sub]
  exact (p d).sub (f d)

lemma Scaled.mul (p : Scaled b k P Q) (h : Base b) (f : Scaled b k F G) :
    Scaled b k (P*F) (Q*G) := by
  intro d
  rw [coeff_mul, coeff_mul, mul_sum, mul_sum]
  refine paired_sum _ _ _ fun i hi ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hi,pow_add,pow_add,mul_mul_mul_comm,mul_mul_mul_comm (upper b⁻¹ k ^ _)]
  exact h.mul (p _) (f _)

lemma Scaled.pow (p : Scaled b k P Q) (h : Base b) (d : ℕ) :
    Scaled b k (P^d) (Q^d) := by
  induction d with
  | zero => simpa using (scaled_one (b:=b) (k:=k))
  | succ d ih => rw [pow_succ,pow_succ]; exact ih.mul h p

lemma scaled_prod (h : Base b) (s : Finset ℕ) (f g : ℕ → ℝ[X])
    (hs : ∀ i ∈ s, Scaled b k (f i) (g i)) :
    Scaled b k (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (scaled_one (b:=b) (k:=k))
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (hs i (by simp)).mul h (ih fun j hj ↦ hs j (mem_insert_of_mem hj))

lemma scaled_geom (h : Base b) (p : IntegralPair b (upper b k*x) (upper b⁻¹ k*y)) (A : ℕ) :
    Scaled b k (geom A x) (geom A y) := by
  intro d
  rw [geom,geom,finsetSum_coeff,finsetSum_coeff,mul_sum,mul_sum]
  exact paired_sum _ _ _ fun i _ ↦ (scaled_linear p).pow h i d

end HigherLucas
