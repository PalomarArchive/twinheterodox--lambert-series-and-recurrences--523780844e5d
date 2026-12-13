module

public import LambertThree.Retest

@[expose] public section
noncomputable section
namespace LambertThree
open Finset
open scoped Classical

variable {V U W X G : Finset ℕ} {n m : ℕ}

theorem parts (h : V.card ≤ n*m) :
    ∃ A : Finset (Finset ℕ), A.card ≤ n ∧
      (∀ Y ∈ A, Y ⊆ V ∧ Y.card ≤ m) ∧ ∀ p ∈ V, ∃ Y ∈ A, p ∈ Y := by
  induction n generalizing V with
  | zero =>
    have he : V = ∅ := card_eq_zero.mp (by simpa using h)
    exact ⟨∅,by simp [he]⟩
  | succ n ih =>
    obtain ⟨B,hb,hc⟩ := exists_subset_card_eq (min_le_right m V.card)
    have he : (V \ B).card ≤ n*m := by
      rw [card_sdiff_of_subset hb,hc]
      rw [Nat.succ_mul] at h
      omega
    obtain ⟨A,ha,hs,hv⟩ := ih he
    refine ⟨insert B A,(card_insert_le ..).trans (by omega),?_,?_⟩
    · intro Y hy
      rcases mem_insert.mp hy with rfl|hh
      · exact ⟨hb,by omega⟩
      exact ⟨(hs _ hh).1.trans sdiff_subset,(hs _ hh).2⟩
    intro p hp
    by_cases hm : p ∈ B
    · exact ⟨B,mem_insert_self ..,hm⟩
    obtain ⟨Y,hY,hm'⟩ := hv _ (mem_sdiff.mpr ⟨hp,hm⟩)
    exact ⟨Y,mem_insert_of_mem hY,hm'⟩

theorem cover (V : Finset ℕ) :
    ∃ F : Finset (Finset ℕ), F.card ≤ 81 ∧
      (∀ W ∈ F, W ⊆ V ∧ 4*W.card ≤ V.card+8) ∧
      ∀ S ⊆ V, S.card ≤ 2 → ∃ W ∈ F, S ⊆ W := by
  obtain ⟨A,ha,hs,hv⟩ := parts (by omega : V.card ≤ 8*(V.card/8+1))
  let B := insert (∅ : Finset ℕ) A
  have hb : B.card ≤ 9 := (card_insert_le ..).trans (by omega)
  have hB (Y) (hy : Y ∈ B) : Y ⊆ V ∧ Y.card ≤ V.card/8+1 := by
    rcases mem_insert.mp hy with rfl|h
    · simp
    exact hs Y h
  let f := fun z : Finset ℕ × Finset ℕ => z.1 ∪ z.2
  refine ⟨(B ×ˢ B).image f,card_image_le.trans ?_,?_,?_⟩
  · rw [card_product];exact Nat.mul_le_mul hb hb
  · intro W hw
    obtain ⟨⟨Y,Z⟩,hm,rfl⟩ := mem_image.mp hw
    obtain ⟨hy,hz⟩ := mem_product.mp hm
    obtain ⟨hy1,hy2⟩ := hB Y hy
    obtain ⟨hz1,hz2⟩ := hB Z hz
    exact ⟨union_subset hy1 hz1,by dsimp [f];have := card_union_le Y Z;omega⟩
  have small (U) (hu : U ⊆ V) (hc : U.card ≤ 1) : ∃ Y ∈ B, U ⊆ Y := by
    by_cases hn : U.Nonempty
    · obtain ⟨p,hp⟩ := hn
      obtain ⟨Y,hy,ht⟩ := hv _ (hu hp)
      exact ⟨Y,mem_insert_of_mem hy,fun q hq => (card_le_one.mp hc p hp q hq) ▸ ht⟩
    exact ⟨∅,mem_insert_self ..,by simp [not_nonempty_iff_eq_empty.mp hn]⟩
  intro S hsv hc
  obtain ⟨U,hu,ht⟩ := exists_subset_card_eq (min_le_right 1 S.card)
  obtain ⟨Y,hY,hy⟩ := small U (hu.trans hsv) (by omega)
  obtain ⟨Z,hZ,hz⟩ := small (S \ U) (sdiff_subset.trans hsv) (by
    rw [card_sdiff_of_subset hu];omega)
  refine ⟨Y ∪ Z,mem_image.mpr ⟨(Y,Z),mem_product.mpr ⟨hY,hZ⟩,rfl⟩,?_⟩
  simpa [union_sdiff_of_subset hu] using union_subset_union hy hz

end LambertThree
