module

public import HigherLucas.Decomposition
public import HigherLucas.Kernel
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Polynomial

variable {c d : ℝ} {s : Finset ℕ} {v : ℕ → ℝ} {A : ℕ}

def residue (s : Finset ℕ) (v : ℕ → ℝ) (A : ℕ) (P : ℝ[X]) (i j : ℕ) :=
  (expansion (s.erase i) v A (v i) P).coeff (A-1-j)

lemma eval_linear (c z : ℝ) : (linear c).eval z = 1-c*z := by simp [linear]

lemma eval_poles_ne {z : ℝ} (A : ℕ) (h : ∀ i ∈ s, 1 - v i*z ≠ 0) :
    (poles s v A).eval z ≠ 0 := by
  rw [poles,eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ by rw [eval_pow,eval_linear]; exact pow_ne_zero _ (h i hi)

lemma eval_fragment (A : ℕ) (P : ℝ[X]) {z : ℝ} (h : ∀ i ∈ s, 1-v i*z ≠ 0) {i : ℕ} (hi : i ∈ s) :
    (fragment s v A P i).eval z / (poles s v A).eval z =
      ∑ j ∈ range A, residue s v A P i j * kernel j (v i*z) := by
  have hf : poles s v A = linear (v i)^A * poles (s.erase i) v A :=
    (mul_prod_erase _ _ hi).symm
  have hx : (poles (s.erase i) v A).eval z ≠ 0 :=
    eval_poles_ne A (fun j hj ↦ h j (mem_of_mem_erase hj))
  rw [fragment,hf,eval_mul,eval_mul,mul_div_mul_right _ _ hx,eval_comp,eval_pow,eval_linear,crop,
    eval_finsetSum, Finset.sum_div,← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [eval_mul,eval_C,eval_pow,eval_X,residue,kernel]
  rw [show (1-v i*z)^A = (1-v i*z)^(A-1-j)*(1-v i*z)^(j+1) by
    rw [←pow_add, show A-1-j+(j+1) = A by omega]]
  have := h i hi
  field_simp

theorem resolve (hA : 0 < A) (hn : ∀ i ∈ s, v i ≠ 0) (hv : Set.InjOn v s)
    (P : ℝ[X]) (hp : P.natDegree < s.card*A) {z : ℝ} (h : ∀ i ∈ s, 1-v i*z ≠ 0) :
    P.eval z / (poles s v A).eval z =
      ∑ i ∈ s, ∑ j ∈ range A, residue s v A P i j * kernel j (v i*z) := by
  conv_lhs => rw [decomposition hA hn hv P hp,eval_finsetSum,Finset.sum_div]
  exact sum_congr rfl fun i hi ↦ eval_fragment A P h hi

end HigherLucas
