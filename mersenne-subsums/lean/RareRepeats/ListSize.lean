module

public import RareRepeats.Catalogue

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial

def tally (L : ℕ → Prop) (X : ℕ) := ((Ioc 0 X).filter L).card

def Quadratic (L : ℕ → Prop) : Prop :=
  ∃ C : ℕ, ∀ X : ℕ, tally L X ≤ C*(Nat.log 2 X+1)^2

theorem list_size : Quadratic common := by
  refine ⟨4000,fun X => ?_⟩
  let n := Nat.log 2 X
  let row := fun r => (range (4000*n)).image (select Nat.Prime r)
  have he : (Ioc 0 X).filter common ⊆ (range (n+1)).biUnion row := by
    intro k hk
    obtain ⟨hk,r,i,hi,rfl⟩ := mem_filter.mp hk
    have h1 : 2^r ≤ X :=
      le_trans (Nat.le_add_right _ (i*width r))
        ((select_range Nat.Prime r i).1.trans (mem_Ioc.mp hk).2)
    have hr : r ≤ n := Nat.le_log_of_pow_le (by decide) h1
    exact mem_biUnion.mpr ⟨r,mem_range.mpr (by omega),mem_image.mpr
      ⟨i,mem_range.mpr (by omega),rfl⟩⟩
  refine (card_le_card he).trans (card_biUnion_le.trans ?_)
  have hi (r) (_ : r ∈ range (n+1)) : (row r).card ≤ 4000*n :=
    card_image_le.trans (le_of_eq (card_range _))
  have hu := sum_le_sum hi
  rw [sum_const,card_range,smul_eq_mul] at hu
  change _ ≤ 4000*(n+1)^2
  nlinarith

end Trial
end RareRepeats
