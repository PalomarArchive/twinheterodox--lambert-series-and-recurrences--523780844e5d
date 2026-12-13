module

public import PrimePairs.Crossing

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

variable {E : Set ℕ} {U V X G : Finset ℕ} {t M R : ℕ}

def heavy (E : Set ℕ) (V U : Finset ℕ) (d : ℕ) :=
  U.filter fun p => p ∉ V ∧ d < (neighbors E V p).card

/-- A finite substitute for classifying the entire graph. Too many
high-degree outside primes would already give a smaller witness. -/
theorem few_heavy (hv : V ⊆ U) (hu : primeSet U) (hg : primeSet G) (hc : V.card ≤ t)
    (ht : 16*R+3 ≤ t) (hr : 0 < R)
    (hsmall : ∀ W ⊆ U, 2*W.card ≤ t → weight E (G ∪ W) < M) :
    (heavy E (G ∪ V) U (M/R)).card < 4*R := by
  by_contra! hn
  obtain ⟨X,hX,hcard⟩ := exists_subset_card_eq hn
  have hxu : X ⊆ U := fun _ hp => (mem_filter.mp (hX hp)).1
  have hxd : Disjoint X (G ∪ V) := disjoint_left.mpr fun _ hp => (mem_filter.mp (hX hp)).2.1
  have hl : 4*M ≤ crossing E (G ∪ V) X := by
    have he : M < (M/R+1)*R := by rw [mul_comm];exact Nat.lt_mul_div_succ M hr
    calc
      _ ≤ 4*((M/R+1)*R) := Nat.mul_le_mul_left _ he.le
      _ = ∑ _p ∈ X, (M/R+1) := by rw [sum_const,smul_eq_mul,hcard];ring
      _ ≤ _ := sum_le_sum fun _ hp => (mem_filter.mp (hX hp)).2.2
  obtain ⟨W,hw,hc',hs⟩ := quarter E G V X
  have hsub : W ∪ X ⊆ U := union_subset (hw.trans hv) hxu
  have hsize : 2*(W ∪ X).card ≤ t := by have := card_union_le W X;omega
  have hlt := hsmall _ hsub hsize
  rw [← union_assoc] at hlt
  have hd : Disjoint X (G ∪ W) := hxd.mono_right (union_subset_union (Subset.refl _) hw)
  have hle := crossing_weight E (hu.sub hxu) (hg.union (hu.sub (hw.trans hv))) hd
  omega

theorem erase_loss (E : Set ℕ) (G V : Finset ℕ) :
    ∑ p ∈ V, (supported E (G ∪ V) \ supported E (G ∪ V.erase p)).card ≤
      2*weight E (G ∪ V) := by
  let S := supported E (G ∪ V)
  let f := fun p n => if n ∉ supported E (G ∪ V.erase p) then 1 else (0:ℕ)
  have he (p) : (S \ supported E (G ∪ V.erase p)).card = ∑ n ∈ S, f p n := by
    simp only [f,sdiff_eq_filter,sum_boole,Nat.cast_id]
  change (∑ p ∈ V, (S \ supported E (G ∪ V.erase p)).card) ≤ 2*S.card
  rw [sum_congr rfl (fun p _ => he p),sum_comm,mul_comm]
  apply le_trans (b:=S.card • (2:ℕ)) _ (by simp)
  apply sum_le_card_nsmul
  intro n hn
  obtain ⟨hm,he'⟩ := mem_filter.mp hn
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hm
  obtain ⟨ha,hb⟩ := mem_product.mp h
  have hsub : V.filter (fun p => a*b ∉ supported E (G ∪ V.erase p)) ⊆ {a,b} := by
    intro p hp
    by_contra hne
    simp only [mem_insert,mem_singleton,not_or] at hne
    have keep (x : ℕ) (hx : x ∈ G ∪ V) (heq : p ≠ x) : x ∈ G ∪ V.erase p := by
      rcases mem_union.mp hx with hg | hv
      · exact mem_union_left _ hg
      exact mem_union_right _ (mem_erase.mpr ⟨heq.symm,hv⟩)
    exact (mem_filter.mp hp).2 (mem_supported (keep _ ha hne.1) (keep _ hb hne.2) he')
  change (∑ p ∈ V, if a*b ∉ supported E (G ∪ V.erase p) then 1 else (0:ℕ)) ≤ _
  rw [sum_boole,Nat.cast_id]
  exact (card_le_card hsub).trans (by simpa using card_insert_le a ({b} : Finset ℕ))

theorem trim (E : Set ℕ) (G V : Finset ℕ) (h : M ≤ weight E (G ∪ V)) :
    ∃ W ⊆ V, M ≤ weight E (G ∪ W) ∧ W.card * (weight E (G ∪ W) - M) ≤ 2*weight E (G ∪ W) := by
  let C := V.powerset.filter fun U => M ≤ weight E (G ∪ U)
  have hv : V ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩
  obtain ⟨W,hW,hmin⟩ := exists_min_image C Finset.card ⟨V,hv⟩
  obtain ⟨hw,hM⟩ := mem_filter.mp hW
  have hw' := mem_powerset.mp hw
  refine ⟨W,hw',hM,?_⟩
  rw [← smul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum ?_) (erase_loss E G W)
  intro p hp
  have hlt : weight E (G ∪ W.erase p) < M := by
    by_contra! hh
    exact (card_erase_lt_of_mem hp).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hw'),hh⟩))
  rw [card_sdiff_of_subset (support_mono E (union_subset_union (Subset.refl _) (erase_subset ..)))]
  exact Nat.sub_le_sub_left hlt.le _

end PrimePairs
