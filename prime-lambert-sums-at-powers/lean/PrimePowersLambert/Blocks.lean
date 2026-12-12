module

public import PrimePowersLambert.Arrays

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def six (l : ℕ) : Finset (ℕ × ℕ × ℤ) :=
  {(0,0,1),(1,4+l,-1),(2,2+2*l,-1),(4,10+4*l,1),(5,8+5*l,1),(6,12+6*l,-1)}

def two (l : ℕ) : Finset (ℕ × ℕ × ℤ) := {(0,0,1),(1,3+l,-1)}

theorem early (l k : ℕ) (h : l < k) (h' : k ≤ l+4) :
    balanced k (six l) ∨ balanced k (two l) := by
  by_cases h₃ : k = l+3
  · right;intro f;subst k
    simp [two,projection];ring_nf
  left;intro f
  have he : k = l+1 ∨ k = l+2 ∨ k = l+4 := by omega
  rcases he with rfl|rfl|rfl <;> simp [six,projection] <;> ring_nf

theorem six_digits (l C k : ℕ) (hC : 10*(k+1) ≤ C)
    (hk : k=0 ∨ l+4 < k) : uniqueDigits C k (six l) := by
  constructor
  · intro t ht
    simp only [six,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [projection] <;> split <;> push_cast <;> first | omega | exact ⟨trivial,by omega⟩
  intro t ht u hu he
  simp only [SetLike.mem_coe,six,mem_insert,mem_singleton] at ht hu
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | (
      simp only [projection] at he;split at he <;> omega)

theorem two_digits (l C k : ℕ) (hC : 10*(k+1) ≤ C)
    (hk : k=0 ∨ l+4 < k) : uniqueDigits C k (two l) := by
  constructor
  · intro t ht
    simp only [two,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl <;> simp only [projection] <;> split <;> push_cast <;> first | omega | exact ⟨trivial,by omega⟩
  intro t ht u hu he
  simp only [SetLike.mem_coe,two,mem_insert,mem_singleton] at ht hu
  rcases ht with rfl|rfl <;> rcases hu with rfl|rfl <;> first | rfl | (
    simp only [projection] at he;split at he <;> omega)

end PrimePowersLambert
