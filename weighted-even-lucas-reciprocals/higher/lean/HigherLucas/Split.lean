module

public import HigherLucas.ScaleLocal

@[expose] public section
noncomputable section
namespace HigherLucas
open Polynomial Finset


variable {b : ℝ} {i k n : ℕ}

theorem split_omit {M : Type*} [CommMonoid M] (f : ℕ → M) (hi : i < n) :
    ∏ j ∈ (range n).erase i, f j =
    (∏ j ∈ range i, f (i-1-j)) * ∏ j ∈ range (n-1-i), f (i+1+j) := by
  have hs : (range n).erase i = range i ∪ Ico (i+1) n := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hd : Disjoint (range i) (Ico (i+1) n) := by
    rw [disjoint_left]
    intro j hj hj'
    simp only [mem_range, mem_Ico] at hj hj'
    omega
  rw [hs,prod_union hd,prod_range_reflect]
  congr 1
  symm
  refine prod_bij' (fun j _ ↦ i+1+j) (fun j _ ↦ j-(i+1)) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [mem_range,mem_Ico]
  all_goals first | omega | simp

def divisor (b : ℝ) (k i : ℕ) :=
  ∏ j ∈ (range (2*k)).erase i, (1-node b k j/node b k i)

theorem divisor_split (hb : b ≠ 0) (hi : i < 2*k) :
    divisor b k i = poch (b⁻¹^2) i * poch (b^2) (2*k-1-i) := by
  rw [divisor,split_omit _ hi,poch,poch]
  congr 1
  · apply prod_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [node,node,←zpow_sub₀ hb,axis_sub,show (2:ℤ)*((↑(i-1-j:ℕ):ℤ)-i) =
      -(↑(2*(j+1):ℕ):ℤ) by omega,zpow_neg,zpow_natCast,←inv_pow,pow_mul]
  · apply prod_congr rfl
    intro j _
    rw [node,node,←zpow_sub₀ hb,axis_sub,show (2:ℤ)*((↑(i+1+j:ℕ):ℤ)-i) =
      (↑(2*(j+1):ℕ):ℤ) by omega,zpow_natCast,pow_mul]

lemma poch_reverse (hb : b ≠ 0) (i : ℕ) :
    poch (b⁻¹^2) i = ((-1:ℝ)^i * b⁻¹^(2*(∑ j ∈ range i, (j+1)))) * poch (b^2) i := by
  induction i with
  | zero => simp [poch_zero]
  | succ i ih =>
    rw [poch_succ,poch_succ,ih,sum_range_succ,mul_add,pow_add b⁻¹,pow_succ (-1:ℝ),
      show 1 - (b⁻¹^2)^(i+1) = -b⁻¹^(2*(i+1)) * (1 - (b^2)^(i+1)) by
        rw [←pow_mul,←pow_mul,inv_pow];field_simp;ring]
    ring

lemma divisor_ne (hb : 1 < b) (k i : ℕ) : divisor b k i ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr fun he ↦ ?_
  have h := (div_eq_one_iff_eq (node_nonzero hb k i)).mp he.symm
  exact (mem_erase.mp hj).1 (distinct hb k h)

end HigherLucas
