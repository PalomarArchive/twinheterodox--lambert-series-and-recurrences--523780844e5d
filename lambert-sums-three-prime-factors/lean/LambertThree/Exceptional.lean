module

public import LambertThree.Extra

@[expose] public section
noncomputable section
namespace LambertThree
open Finset
open scoped Classical

variable {V U G : Finset ℕ} {M L t : ℕ} {E : Set ℕ}

theorem exceptional (h : Rank E) (hv : V ⊆ U) (ht : V.card ≤ t) (hb : 8192*L+8 ≤ t)
    (hm : ∀ Q ⊆ U, 2*Q.card ≤ t → cost E (G ∪ Q) < M) :
    ∃ B ⊆ U, B.card ≤ 165888*L ∧
      ∀ X ⊆ U \ B, X.card ≤ L → cost E (G ∪ (V ∪ X)) ≤ cost E (G ∪ V) + M/16 := by
  obtain ⟨F,hc,hf,hs⟩ := cover V
  choose! b hu hl he using fun W hW =>
    block_part h hv ht hb (hf W hW).1 (hf W hW).2 hm
  refine ⟨F.biUnion b,biUnion_subset.mpr hu,?_,?_⟩
  · exact (card_biUnion_le_card_mul F b _ hl).trans ((Nat.mul_le_mul_right _ hc).trans_eq (by ring))
  intro X hx hX
  let f := fun W => extra E G V W X
  have he' (W) (hw : W ∈ F) : (f W).card ≤ M/2048 := by
    apply he W hw X _ hX
    exact hx.trans (sdiff_subset_sdiff (Subset.refl _)
      (fun _ hp => mem_biUnion.mpr ⟨W,hw,hp⟩))
  have sub : edges E (G ∪ (V ∪ X)) ⊆ edges E (G ∪ V) ∪ F.biUnion f := by
    intro m hm'
    by_cases ha : m ∈ edges E (G ∪ V)
    · exact mem_union_left _ ha
    obtain ⟨hem,hsub⟩ := h.mem.mp hm'
    have hn : (m.primeFactors ∩ V).card < m.primeFactors.card := by
      apply card_lt_card
      refine ⟨inter_subset_left,?_⟩
      exact fun h' => ha (h.mem.mpr ⟨hem,h'.trans (inter_subset_right.trans subset_union_right)⟩)
    obtain ⟨W,hW,hpart⟩ := hs (m.primeFactors ∩ V) inter_subset_right (by have := h.card hem;omega)
    apply mem_union_right
    refine mem_biUnion.mpr ⟨W,hW,mem_sdiff.mpr ⟨h.mem.mpr ⟨hem,?_⟩,ha⟩⟩
    intro p hp
    have hp' := hsub hp
    simp only [mem_union] at hp' ⊢
    exact hp'.imp_right (fun hvx => hvx.imp_left (fun hy => hpart (mem_inter.mpr ⟨hp,hy⟩)))
  refine (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  exact (card_biUnion_le_card_mul F f _ he').trans ((Nat.mul_le_mul_right _ hc).trans (by omega))

end LambertThree
