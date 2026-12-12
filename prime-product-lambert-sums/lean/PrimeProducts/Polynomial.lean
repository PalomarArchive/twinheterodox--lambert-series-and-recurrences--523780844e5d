module

public import PrimeProducts.Obstruction
public import Mathlib.Algebra.Group.ForwardDiff

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

open Polynomial
open scoped Classical

def delta (P : ℚ[X]) (k : ℕ) := (fwdDiff (1:ℚ))^[k] P.eval 0

theorem newton (P : ℚ[X]) (n : ℕ) :
    P.eval (n:ℚ) = ∑ j ∈ range (P.natDegree+1), delta P j * n.choose j := by
  have h : P.eval (n:ℚ) = ∑ j ∈ range (n+1), delta P j * n.choose j := by
    simpa only [nsmul_eq_mul,mul_one,zero_add,delta,mul_comm] using
      shift_eq_sum_fwdDiff_iter (1:ℚ) P.eval n 0
  rw [h]
  rcases le_total n P.natDegree with hl|hl
  · apply sum_subset (range_mono (Nat.succ_le_succ hl))
    intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (by simp at hj;omega : n < j)]
    simp
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hl))
  intro j _ hj
  rw [delta,Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (by simp at hj;omega : P.natDegree < j)]
  simp

theorem delta_top (P : ℚ[X]) (hp : 0 < P.natDegree) : delta P P.natDegree ≠ 0 := by
  have hn : P ≠ 0 := by rintro rfl; simp at hp
  have hf := Nat.factorial_pos P.natDegree
  rw [delta,P.fwdDiff_iter_degree_eq_factorial]
  simp [hn,show P.natDegree.factorial ≠ 0 from hf.ne']

def polynomialTerm (b : ℕ) (P : ℚ[X]) (k : ℕ) : ℝ :=
  (↑(P.eval ((k+1).primeFactors.card:ℚ) : ℚ) : ℝ)*((b:ℝ)⁻¹)^(k+1)

theorem polynomial_expansion (b : ℕ) (P : ℚ[X]) (hb : 2 ≤ b) :
    HasSum (polynomialTerm b P)
      (∑ j ∈ range (P.natDegree+1), (delta P j:ℝ)*products b j) := by
  have he (j : ℕ) := ((convergence b j hb).2.hasSum.mul_left (delta P j:ℝ))
  simp_rw [expansion b _ hb]
  apply (hasSum_sum (s:=range (P.natDegree+1)) (fun j _ => he j)).congr_fun
  intro k
  rw [polynomialTerm,newton]
  push_cast
  simp only [binomTerm,sum_mul,mul_assoc]

theorem zero_layer (b : ℕ) : products b 0 = 1/((b:ℝ)-1) := by
  have h (m : ℕ) : layer 0 m ↔ m = 1 := by
    constructor
    · rintro ⟨hs,hm⟩
      have he := Nat.prod_primeFactors_of_squarefree hs
      rw [card_eq_zero.mp hm,prod_empty] at he
      exact he.symm
    rintro rfl
    simp [layer]
  simp [products,h]

theorem polynomial_irrational (b : ℕ) (P : ℚ[X]) (hb : 2 ≤ b) (hp : 0 < P.natDegree) :
    Irrational (∑' k, polynomialTerm b P k) := by
  rintro ⟨r,hr⟩
  let S := (range (P.natDegree+1)).erase 0
  have h₁ : (↑(delta P 0 / ((b:ℚ)-1) - r):ℝ) +
      ∑ j ∈ S, (delta P j:ℝ)*products b j = 0 := by
    rw [(polynomial_expansion b P hb).tsum_eq,
      ← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < P.natDegree+1)),zero_layer] at hr
    push_cast
    unfold S
    rw [hr]
    ring
  have ht := independent b S (delta P) _ hb
    (fun j hj => Nat.pos_of_ne_zero (mem_erase.mp hj).1) h₁
  exact delta_top P hp (ht.2 _ (mem_erase.mpr ⟨hp.ne',mem_range.mpr (by omega)⟩))

end PrimeProducts
