module

public import LambertThree.Box

@[expose] public section
noncomputable section
namespace LambertThree.Box
open PrimePairs Finset
open scoped Classical

variable {C e x y : ℕ}

def embed (z : Lost C) : Cube C :=
  (⟨C+z.1.val,by omega⟩,⟨C+z.2.1.val,by omega⟩,⟨C+z.2.2.val,by omega⟩)

theorem embed_injective : Function.Injective (embed (C:=C)) := by
  intro i j h
  simp only [embed,Prod.mk.injEq,Fin.mk.injEq,Nat.add_left_cancel_iff,Fin.val_inj] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

theorem mate (A W t : ℕ) (he : e < C) (hx : x < C) (hy : y < C) (i : Lost C) :
    ∃ j : Cube C, 8*C ≤ j.1.val ∧
      digit A W (t+box A W e x y) t j = digit A W (t+box A W e x y) t (embed i) := by
  let j : Cube C := (⟨15*C+e-i.1.val,by omega⟩,⟨15*C+x-i.2.1.val,by omega⟩,
    ⟨15*C+y-i.2.2.val,by omega⟩)
  refine ⟨j,by dsimp [j];omega,reflect _ _ _ _ _ _ ?_⟩
  have a : j.1.val+(embed i).1.val=16*C+e := by dsimp [j,embed];omega
  have b : j.2.1.val+(embed i).2.1.val=16*C+x := by dsimp [j,embed];omega
  have c : j.2.2.val+(embed i).2.2.val=16*C+y := by dsimp [j,embed];omega
  unfold key cap box
  nlinarith only [congrArg (A * ·) a,congrArg (W * ·) b,congrArg (W*A * ·) c]

theorem compressed (A W t : ℕ) (he : e < C) (hx : x < C) (hy : y < C) :
    4*(univ.image (digit (C:=C) A W (t+box A W e x y) t)).card ≤ 3*Fintype.card (Cube C) := by
  let f := digit (C:=C) A W (t+box A W e x y) t
  let U := univ.image (embed (C:=C))
  let V := univ \ U
  have cover : univ.image f ⊆ V.image f := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    by_cases h : i ∈ U
    · obtain ⟨z,_,rfl⟩ := mem_image.mp h
      obtain ⟨j,hj,heq⟩ := mate A W t he hx hy z
      refine mem_image.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,?_⟩,heq⟩
      intro h'
      obtain ⟨u,_,rfl⟩ := mem_image.mp h'
      dsimp [embed] at hj
      omega
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  have ucard : U.card = Fintype.card (Lost C) := (card_image_of_injective _ embed_injective).trans card_univ
  have vcard : V.card + U.card = Fintype.card (Cube C) :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
  have hu : Fintype.card (Cube C) ≤ 4*Fintype.card (Lost C) := by
    simp only [Cube,Lost,Fintype.card_prod,Fintype.card_fin]
    ring_nf
    omega
  exact (Nat.mul_le_mul_left 4 ((card_le_card cover).trans card_image_le)).trans (by omega)

end LambertThree.Box
