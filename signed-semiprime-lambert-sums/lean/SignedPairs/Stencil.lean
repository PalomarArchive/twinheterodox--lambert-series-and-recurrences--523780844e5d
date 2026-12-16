module

public import PrimeWords.Rows
public import Mathlib.Tactic.IntervalCases

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords

abbrev Cell := Bool × Fin 6

def left (b : Bool) : ℤ := if b then 48 else 0

def column (i : Cell) := left i.1 + x i.2
def ordinate (i : Cell) := 3 * left i.1 + y i.2
def polarity (i : Cell) := (if i.1 then -1 else 1) * sign i.2

theorem cell_extent (i : Cell) :
    0 ≤ column i ∧ column i < 64 ∧ 0 ≤ ordinate i ∧ ordinate i ≤ 4*column i ∧
    (polarity i = 1 ∨ polarity i = -1) := by
  rcases i with ⟨b,i⟩
  cases b <;> fin_cases i <;> decide

theorem origin : column (false,0) = 0 ∧ ordinate (false,0) = 0 ∧ polarity (false,0) = 1 := by
  decide

private theorem smaller :
    ∀ i j : Fin 6, x i < x j → y j - y i ≤ 4*(x j-x i) := by decide

private theorem unique : ∀ i j : Fin 6, x i = x j → i = j := by decide

theorem columns : Function.Injective column := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have hi : 0 ≤ x i ∧ x i ≤ 6 := (by decide : ∀ l, 0 ≤ x l ∧ x l ≤ 6) i
  have hj : 0 ≤ x j ∧ x j ≤ 6 := (by decide : ∀ l, 0 ≤ x l ∧ x l ≤ 6) j
  cases a <;> cases b <;> norm_num [column,left] at h <;>
    first | omega | exact Prod.ext rfl (unique _ _ h)

theorem slope {i j : Cell} (h : column i < column j) :
    ordinate j - ordinate i ≤ 4*(column j - column i) := by
  obtain ⟨a,i⟩ := i
  obtain ⟨b,j⟩ := j
  have hx : ∀ l, 0 ≤ x l ∧ x l ≤ 6 ∧ 0 ≤ y l ∧ y l ≤ 12 := by decide
  have hi := hx i
  have hj := hx j
  have hh := smaller i j
  cases a <;> cases b <;> norm_num [column,ordinate,left] at h ⊢ <;> omega

private theorem cancel_six (k : ℤ) (h : k = 1 ∨ k = 2 ∨ k = 4) (F : ℤ → ℤ) :
    (∑ i, sign i * F (k*x i - y i)) = 0 := by
  rcases h with rfl|rfl|rfl <;> norm_num [Fin.sum_univ_succ,sign,x,y]
  ring

theorem cell_cancel (k : ℤ) (h : 0 < k) (hu : k ≤ 4) (F : ℤ → ℤ) :
    (∑ i, polarity i * F (k*column i - ordinate i)) = 0 := by
  rw [Fintype.sum_prod_type]
  by_cases h3 : k = 3
  · subst k
    rw [Fintype.sum_bool,← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    simp [polarity,left,column,ordinate]
    ring_nf
  apply sum_eq_zero
  intro a _
  convert cancel_six k (by omega)
    (fun z => (if a then -1 else 1) * F (z + (k-3)*left a)) using 1
  apply sum_congr rfl
  intro i _
  simp only [column,ordinate,polarity]
  ring_nf

end SignedPairs
