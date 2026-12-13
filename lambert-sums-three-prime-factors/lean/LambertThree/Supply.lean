module

public import LambertThree.Support

@[expose] public section
noncomputable section
namespace LambertThree
open PrimePairs Finset
open scoped Classical

def Rich (E : Set ℕ) (G U : Finset ℕ) (M t P : ℕ) : Prop :=
  ∀ Z : Finset ℕ, Z.card ≤ P → ∃ V ⊆ U \ Z, V.card ≤ t ∧ M ≤ cost E (G ∪ V)

def family (E : Set ℕ) (Y : ℕ) (G : Finset ℕ) :=
  (edges E (pool Y)).filter fun m => G ⊆ m.primeFactors

variable {D Y M t P n : ℕ} {E : Set ℕ} {G U Z : Finset ℕ}

theorem thin (h : Rank E) (hw : M ≤ cost E (G ∪ U)) :
    ∃ V ⊆ U, V.card ≤ 3*M ∧ M ≤ cost E (G ∪ V) := by
  obtain ⟨F,hF,hc⟩ := exists_subset_card_eq (show M ≤ (edges E (G ∪ U)).card from hw)
  let V := (F.biUnion Nat.primeFactors) \ G
  have hm (m) (h' : m ∈ F) := h.mem.mp (hF h')
  refine ⟨V,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hp',hn⟩ := mem_sdiff.mp hp
    obtain ⟨m,hf,ht⟩ := mem_biUnion.mp hp'
    exact (mem_union.mp ((hm m hf).2 ht)).resolve_left hn
  · exact (card_le_card sdiff_subset).trans ((card_biUnion_le_card_mul F Nat.primeFactors 3
      (fun m hf => h.card (hm m hf).1)).trans_eq (by rw [hc,mul_comm]))
  rw [← hc]
  apply card_le_card
  intro m hf
  refine h.mem.mpr ⟨(hm m hf).1,?_⟩
  intro p hp
  by_cases hn : p ∈ G
  · exact mem_union_left _ hn
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨m,hf,hp⟩,hn⟩)

theorem extend (h : Rank E) (hn : ¬ Rich E G (free D Y G) M (3*M) P)
    (hc : M + (D+1+P)*n ≤ (family E Y G).card) :
    ∃ p ∈ pool Y, p ∉ G ∧ n ≤ (family E Y (insert p G)).card := by
  unfold Rich at hn
  push Not at hn
  obtain ⟨Z,hz,hsmall⟩ := hn
  let U := free D Y G \ Z
  have low : cost E (G ∪ U) < M := by
    by_contra! hm
    obtain ⟨V,hV,hs,hw⟩ := thin h hm
    exact (hsmall V hV hs).not_ge hw
  let X := ((pool Y) ∩ (Iic D ∪ Z)) \ G
  let f := fun p => family E Y (insert p G)
  have sub : family E Y G ⊆ edges E (G ∪ U) ∪ X.biUnion f := by
    intro m hm
    obtain ⟨he,hg⟩ := mem_filter.mp hm
    obtain ⟨hE,hp⟩ := h.mem.mp he
    by_cases hs : m.primeFactors ⊆ G ∪ U
    · exact mem_union_left _ (h.mem.mpr ⟨hE,hs⟩)
    obtain ⟨p,hpf,hn⟩ := not_subset.mp hs
    simp only [mem_union,not_or] at hn
    have ht : p ∈ Iic D ∪ Z := by
      by_contra ht
      simp only [mem_union,not_or] at ht
      exact hn.2 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hp hpf,ht.1⟩,hn.1⟩,ht.2⟩)
    have hx : p ∈ X := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hp hpf,ht⟩,hn.1⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,hx,mem_filter.mpr
      ⟨he,insert_subset hpf hg⟩⟩)
  have hx : X.card ≤ D+1+P := by
    exact (card_le_card (sdiff_subset.trans inter_subset_right)).trans
      ((card_union_le ..).trans (Nat.add_le_add (by simp) hz))
  by_contra! hbad
  have hb : (X.biUnion f).card ≤ (D+1+P)*n :=
    (card_biUnion_le_card_mul X f n (fun p hp =>
      (hbad p (mem_inter.mp (mem_sdiff.mp hp).1).1 (mem_sdiff.mp hp).2).le)).trans
      (Nat.mul_le_mul_right _ hx)
  exact (not_lt.mpr hc) ((card_le_card sub).trans_lt ((card_union_le ..).trans_lt
    (Nat.add_lt_add_of_lt_of_le low hb)))

end LambertThree
