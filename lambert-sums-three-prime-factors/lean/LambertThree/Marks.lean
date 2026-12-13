module

public import LambertThree.Trim

@[expose] public section
noncomputable section
namespace LambertThree
open Finset PrimePairs
open scoped Classical

variable {ι : Type} [Fintype ι] {E : Set ℕ} {G Z : Finset ℕ} {M t L P D Y Y' : ℕ}

structure Marks (E : Set ℕ) (G : Finset ℕ) (D Y Y' M L : ℕ) (T : ι → Finset ℕ)
    (bad : Finset ℕ) : Prop where
  privateSet : ∀ i, T i ⊆ free D Y G
  separate : Pairwise (Function.onFun Disjoint T)
  small : ∀ i, (T i).card ≤ 3*M
  weight_on : ∀ i, M ≤ cost E (G ∪ T i)
  outside : bad ⊆ free D Y' G
  control : ∀ i, ∀ X ⊆ free D Y' G \ bad, X.card ≤ L →
    cost E (G ∪ (T i ∪ X)) ≤ M + M/8

theorem mark_selection (he : Rank E) (hg : G.card ≤ 2)
    (hbig : (8192*L+64)^3 < M)
    (hy : Y ≤ Y') (hz : Z ⊆ free D Y' G) (ht : t ≤ 3*M)
    (h : Rich E G (free D Y G \ Z) M t P)
    (hs : ∀ W ⊆ free D Y' G \ Z, 2*W.card ≤ t → cost E (G ∪ W) < M)
    (F : Finset ℕ) (hf : F.card + Fintype.card ι*(3*M) ≤ P) :
    ∃ (T : ι → Finset ℕ) (bad : Finset ℕ), Marks E G D Y Y' M L T bad ∧
      (∀ i, Disjoint (T i) F) ∧ bad.card ≤ Z.card + Fintype.card ι*(165888*L) := by
  let Q := P-F.card
  have hQ : Fintype.card ι*t ≤ Q := by
    have := Nat.mul_le_mul_left (Fintype.card ι) ht
    unfold Q
    omega
  have h' : Rich E G (free D Y G \ Z) M t (Q+F.card) := by
    rwa [Nat.sub_add_cancel (show F.card ≤ P by omega)]
  obtain ⟨A,hsep,ha⟩ := (h'.delete (le_refl F.card)).disjoint hQ
  choose T hsub hlo hcost hup using fun i => trim he hg hbig (ha i).2.2
  let U := free D Y' G \ Z
  have hT (i) : T i ⊆ U :=
    (hsub i).trans ((ha i).1.trans (sdiff_subset.trans (sdiff_subset_sdiff
      (free_mono D G hy) (Subset.refl Z))))
  have size (i) := (card_le_card (hsub i)).trans (ha i).2.1
  choose B hB hB' hB'' using fun i =>
    exceptional he (hT i) (size i) ((hlo i).trans (size i)) hs
  let bad := Z ∪ univ.biUnion B
  refine ⟨T,bad,⟨?_,?_,fun i => (size i).trans ht,hcost,?_,?_⟩,?_,?_⟩
  · intro i
    exact (hsub i).trans ((ha i).1.trans (sdiff_subset.trans sdiff_subset))
  · exact fun i j hij => (hsep hij).mono (hsub i) (hsub j)
  · exact union_subset hz (biUnion_subset.mpr fun i _ => (hB i).trans sdiff_subset)
  · intro i X hx hc
    have hX : X ⊆ U \ B i := by
      intro p hp
      obtain ⟨hh,hn⟩ := mem_sdiff.mp (hx hp)
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hh,fun h => hn (mem_union_left _ h)⟩,
        fun h => hn (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩))⟩
    exact (hB'' i X hX hc).trans (by have := hup i;omega)
  · exact fun i => disjoint_left.mpr fun _ hm => (mem_sdiff.mp ((ha i).1 (hsub i hm))).2
  · exact (card_union_le ..).trans (Nat.add_le_add_left
      (card_biUnion_le_card_mul univ B _ (fun i _ => hB' i)) _)

end LambertThree
