module

public import LambertThree.Exceptional

@[expose] public section
noncomputable section
namespace LambertThree
open Finset
open scoped Classical

variable {V G : Finset ℕ} {L M : ℕ} {E : Set ℕ}

theorem erase_loss (h : Rank E) (G V : Finset ℕ) :
    ∑ p ∈ V, (edges E (G ∪ V) \ edges E (G ∪ V.erase p)).card ≤
      3*cost E (G ∪ V) := by
  let S := edges E (G ∪ V)
  let f := fun p n => if n ∉ edges E (G ∪ V.erase p) then 1 else (0:ℕ)
  have he (p) : (S \ edges E (G ∪ V.erase p)).card = ∑ n ∈ S, f p n := by
    simp only [f,sdiff_eq_filter,sum_boole,Nat.cast_id]
  change (∑ p ∈ V, (S \ edges E (G ∪ V.erase p)).card) ≤ 3*S.card
  rw [sum_congr rfl (fun p _ => he p),sum_comm,mul_comm]
  apply le_trans (b:=S.card • (3:ℕ)) _ (by simp)
  apply sum_le_card_nsmul
  intro n hn
  obtain ⟨hn',hs⟩ := h.mem.mp hn
  have hsub : V.filter (fun p => n ∉ edges E (G ∪ V.erase p)) ⊆ n.primeFactors := by
    intro p hp
    by_contra hne
    apply (mem_filter.mp hp).2
    refine h.mem.mpr ⟨hn',?_⟩
    intro q hq
    rcases mem_union.mp (hs hq) with hg|hv
    · exact mem_union_left _ hg
    exact mem_union_right _ (mem_erase.mpr ⟨by rintro rfl;contradiction,hv⟩)
  change (∑ p ∈ V, if n ∉ edges E (G ∪ V.erase p) then 1 else (0:ℕ)) ≤ _
  rw [sum_boole,Nat.cast_id]
  exact (card_le_card hsub).trans (h.card hn')

theorem trim (h : Rank E) (hg : G.card ≤ 2) (hbig : (8192*L+64)^3 < M)
    (hw : M ≤ cost E (G ∪ V)) :
    ∃ W ⊆ V, 8192*L+8 ≤ W.card ∧ M ≤ cost E (G ∪ W) ∧ cost E (G ∪ W) ≤ M+M/16 := by
  let C := V.powerset.filter fun U => M ≤ cost E (G ∪ U)
  have hv : V ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hw⟩
  obtain ⟨W,hW,hmin⟩ := exists_min_image C Finset.card ⟨V,hv⟩
  obtain ⟨hs,hM⟩ := mem_filter.mp hW
  have hw' := mem_powerset.mp hs
  have hl : 8192*L+61 ≤ W.card := by
    by_contra! hlt
    have := card_union_le G W
    exact hbig.not_ge (hM.trans ((cost_bound ..).trans (Nat.pow_le_pow_left (by omega) _)))
  have bound : W.card*(cost E (G ∪ W)-M) ≤ 3*cost E (G ∪ W) := by
    rw [← smul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum ?_) (erase_loss h G W)
    intro p hp
    have hlt : cost E (G ∪ W.erase p) < M := by
      by_contra! hh
      exact (card_erase_lt_of_mem hp).not_ge (hmin _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans hw'),hh⟩))
    rw [card_sdiff_of_subset (h.mono (union_subset_union (Subset.refl _) (erase_subset ..)))]
    exact Nat.sub_le_sub_left hlt.le _
  have hlow := (Nat.mul_le_mul_right _ (show 51 ≤ W.card by omega)).trans bound
  exact ⟨W,hw',by omega,hM,by omega⟩

end LambertThree
