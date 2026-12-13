module

public import LambertThree.Parts

@[expose] public section
noncomputable section
namespace LambertThree
open Finset
open scoped Classical

variable {V U W X G B : Finset ℕ} {M L t : ℕ} {E : Set ℕ}

def extra (E : Set ℕ) (G V W X : Finset ℕ) := edges E (G ∪ (W ∪ X)) \ edges E (G ∪ V)

theorem gain (h : Rank E) (hw : W ⊆ V) (hd : Disjoint X B) :
    cost E (G ∪ (W ∪ B)) + (extra E G V W X).card ≤ cost E (G ∪ (W ∪ (B ∪ X))) := by
  have dis : Disjoint (edges E (G ∪ (W ∪ B))) (extra E G V W X) := by
    apply disjoint_left.mpr
    intro n hn hx
    obtain ⟨he,hb⟩ := h.mem.mp hn
    obtain ⟨hm,hno⟩ := mem_sdiff.mp hx
    apply hno
    refine h.mem.mpr ⟨he,?_⟩
    intro p hp
    have h1 := hb hp
    have h2 := (h.mem.mp hm).2 hp
    simp only [mem_union] at h1 h2 ⊢
    exact h1.elim Or.inl (fun h' => h'.elim (fun hw' => Or.inr (hw hw'))
      (fun hb' => h2.elim Or.inl (fun h'' => Or.inr (hw
        (h''.resolve_right fun hx' => disjoint_left.mp hd hx' hb')))))
  unfold cost
  rw [← card_union_of_disjoint dis]
  exact card_le_card (union_subset (h.mono (by grind)) (sdiff_subset.trans (h.mono (by grind))))

theorem block_part (h : Rank E) (hv : V ⊆ U) (ht : V.card ≤ t) (hb : 8192*L+8 ≤ t)
    (hw : W ⊆ V) (hs : 4*W.card ≤ V.card+8)
    (hm : ∀ Q ⊆ U, 2*Q.card ≤ t → cost E (G ∪ Q) < M) :
    ∃ B ⊆ U, B.card ≤ 2048*L ∧
      ∀ X ⊆ U \ B, X.card ≤ L → (extra E G V W X).card ≤ M/2048 := by
  by_contra! hn
  have pack (k : ℕ) (hk : k ≤ 2048) :
      ∃ B ⊆ U, B.card ≤ k*L ∧ k*(M/2048+1) ≤ cost E (G ∪ (W ∪ B)) := by
    induction k with
    | zero => exact ⟨∅,empty_subset _,by simp⟩
    | succ k ih =>
      obtain ⟨B,hB,hc,hl⟩ := ih (by omega)
      obtain ⟨X,hx,hX,hg⟩ := hn B hB (hc.trans (Nat.mul_le_mul_right _ (by omega)))
      obtain ⟨hxu,hd⟩ := subset_sdiff.mp hx
      refine ⟨B ∪ X,union_subset hB hxu,?_,?_⟩
      · rw [Nat.succ_mul]
        exact (card_union_le ..).trans (Nat.add_le_add hc hX)
      rw [Nat.succ_mul]
      exact (Nat.add_le_add hl hg).trans (gain h hw hd)
  obtain ⟨B,hB,hc,hl⟩ := pack 2048 le_rfl
  have hu := hm (W ∪ B) (union_subset (hw.trans hv) hB) (by have := card_union_le W B;omega)
  omega

end LambertThree
