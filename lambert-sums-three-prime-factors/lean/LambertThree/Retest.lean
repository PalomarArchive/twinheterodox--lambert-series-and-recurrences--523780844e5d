module

public import LambertThree.Center

@[expose] public section
noncomputable section
namespace LambertThree
open PrimePairs Finset
open scoped Classical

variable {D M t P n : ℕ} {E : Set ℕ} {G U Z : Finset ℕ}

theorem Rich.delete {Q : ℕ} (h : Rich E G U M t (P+Q)) (hz : Z.card ≤ Q) :
    Rich E G (U \ Z) M t P := by
  intro B hb
  obtain ⟨V,hv,ht,hw⟩ := h (B ∪ Z) ((card_union_le ..).trans (Nat.add_le_add hb hz))
  refine ⟨V,?_,ht,hw⟩
  intro x hx
  obtain ⟨hu,hn⟩ := mem_sdiff.mp (hv hx)
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu,fun e => hn (mem_union_right _ e)⟩,
    fun e => hn (mem_union_left _ e)⟩

/-- Retest at increasing heights while halving the size allowed per
witness. A failed test gives a single exceptional set for all smaller sets. -/
theorem retest (Y : ℕ → ℕ) (hG : G.card ≤ 2) (hM : 27 < M)
    (ht : t < 2^n) (hi : Rich E G (free D (Y 0) G) M t (P*n)) :
    ∃ j < n, ∃ s ≤ t, ∃ Z ⊆ free D (Y (j+1)) G, Z.card ≤ P*n ∧
      Rich E G (free D (Y j) G \ Z) M s P ∧
      ∀ W ⊆ free D (Y (j+1)) G \ Z, 2*W.card ≤ s → cost E (G ∪ W) < M := by
  induction n generalizing t Y with
  | zero =>
    obtain ⟨V,_,hs,hw⟩ := hi ∅ (by simp)
    have he : V = ∅ := card_eq_zero.mp (by simp at ht;omega)
    rw [he,union_empty] at hw
    have he' := (cost_bound E G).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hG 1) 3)
    omega
  | succ n ih =>
    by_cases hh : Rich E G (free D (Y 1) G) M (t/2) (P*n)
    · rw [pow_succ] at ht
      obtain ⟨j,hj,s,hs,Z,hZ,hc,h₁,h₂⟩ :=
        ih (fun i => Y (i+1)) (t:=t/2) (by omega) hh
      exact ⟨j+1,by omega,s,by omega,Z,hZ,hc.trans (by rw [Nat.mul_succ];omega),h₁,h₂⟩
    unfold Rich at hh
    push Not at hh
    obtain ⟨B,hb,hsmall⟩ := hh
    let Z := free D (Y 1) G ∩ B
    have hz : Z.card ≤ P*n := (card_le_card inter_subset_right).trans hb
    rw [Nat.mul_succ,add_comm] at hi
    refine ⟨0,by omega,t,le_rfl,Z,inter_subset_left,
      hz.trans (by rw [Nat.mul_succ];omega),hi.delete hz,?_⟩
    intro W hw hh
    apply hsmall W _ (by omega)
    intro x hx
    obtain ⟨hm,hn⟩ := mem_sdiff.mp (hw hx)
    exact mem_sdiff.mpr ⟨hm,fun e => hn (mem_inter.mpr ⟨hm,e⟩)⟩

theorem Rich.disjoint {ι : Type} [Fintype ι] (h : Rich E G U M t P) (hs : Fintype.card ι*t ≤ P) :
    ∃ V : ι → Finset ℕ, Pairwise (Function.onFun Disjoint V) ∧
      ∀ i, V i ⊆ U ∧ (V i).card ≤ t ∧ M ≤ cost E (G ∪ V i) := by
  classical
  suffices ∀ I : Finset ι, ∃ V : ι → Finset ℕ,
      (I : Set ι).PairwiseDisjoint V ∧
      ∀ i ∈ I, V i ⊆ U ∧ (V i).card ≤ t ∧ M ≤ cost E (G ∪ V i) by
    obtain ⟨V,hv,hc⟩ := this univ
    exact ⟨V,fun i j hne => hv (mem_univ i) (mem_univ j) hne,fun i => hc i (mem_univ _)⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨V,hv,hc⟩ := ih
    have hsize : (I.biUnion V).card ≤ P :=
      (card_biUnion_le_card_mul I V t (fun j hj => (hc j hj).2.1)).trans
        ((Nat.mul_le_mul_right _ (card_le_univ I)).trans hs)
    obtain ⟨T,ht,ht',hw⟩ := h _ hsize
    have hd (j) (hj : j ∈ I) : Disjoint T (V j) := by
      exact disjoint_left.mpr fun x hx hx' =>
        (mem_sdiff.mp (ht hx)).2 (mem_biUnion.mpr ⟨j,hj,hx'⟩)
    refine ⟨Function.update V i T,?_,?_⟩
    · intro j hj k hk hne
      unfold Function.onFun
      rcases mem_insert.mp hj with rfl|hjI <;> rcases mem_insert.mp hk with rfl|hk
      · exact (hne rfl).elim
      · simpa [Function.update_of_ne hne.symm] using hd k hk
      · simpa [Function.update_of_ne hne] using (hd j hjI).symm
      · rw [Function.update_of_ne (show j ≠ i by rintro rfl;contradiction),
          Function.update_of_ne (show k ≠ i by rintro rfl;contradiction)]
        exact hv hjI hk hne
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [Function.update_self]
      exact ⟨ht.trans sdiff_subset,ht',hw⟩
    · rw [Function.update_of_ne (show j ≠ i by rintro rfl;contradiction)]
      exact hc _ hj

end LambertThree
