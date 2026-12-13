module

public import PrimePairs.Heavy

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

def pool (Y : ℕ) := (Iic Y).filter Nat.Prime

def free (D Y : ℕ) (G : Finset ℕ) := (pool Y \ Iic D) \ G

/-- A witness survives every deletion of at most P candidate primes. -/
def Rich (E : Set ℕ) (G U : Finset ℕ) (M t P : ℕ) : Prop :=
  ∀ Z : Finset ℕ, Z.card ≤ P → ∃ V ⊆ U \ Z, V.card ≤ t ∧ M ≤ weight E (G ∪ V)

variable {D Y M t P : ℕ} {E : Set ℕ} {G U Z : Finset ℕ}

theorem mem_free {p : ℕ} : p ∈ free D Y G ↔ (p ≤ Y ∧ p.Prime) ∧ D < p ∧ p ∉ G := by
  simp [free,pool,and_assoc]

theorem free_mono (D : ℕ) (G : Finset ℕ) {Y Y' : ℕ} (h : Y ≤ Y') :
    free D Y G ⊆ free D Y' G := by
  intro p hp
  obtain ⟨⟨hy,hp⟩,hd,hg⟩ := mem_free.mp hp
  exact mem_free.mpr ⟨⟨hy.trans h,hp⟩,hd,hg⟩

theorem pool_primes (Y : ℕ) : primeSet (pool Y) := fun _ h => (mem_filter.mp h).2
theorem free_primes (D Y : ℕ) (G : Finset ℕ) : primeSet (free D Y G) :=
  fun _ h => (mem_free.mp h).1.2

theorem population (h : Graph E) (Y : ℕ) :
    ((Iic Y).filter (· ∈ E)).card ≤ weight E (pool Y) := by
  apply card_le_card
  intro n hn
  obtain ⟨hy,he⟩ := mem_filter.mp hn
  obtain ⟨p,q,hp,hq,_,rfl⟩ := h n he
  have hpq := Nat.mul_pos hp.pos hq.pos
  exact mem_supported
    (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_of_dvd hpq (dvd_mul_right ..)).trans (mem_Iic.mp hy)),hp⟩)
    (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_of_dvd hpq (dvd_mul_left ..)).trans (mem_Iic.mp hy)),hq⟩) he

theorem thin (E : Set ℕ) (U : Finset ℕ) (hw : M ≤ weight E U) :
    ∃ V ⊆ U, V.card ≤ 2*M ∧ M ≤ weight E V := by
  obtain ⟨F,hF,hc⟩ := exists_subset_card_eq (show M ≤ (supported E U).card from hw)
  have h (n) (hn : n ∈ F) : ∃ p q : ℕ, p ∈ U ∧ q ∈ U ∧ n=p*q := by
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp (mem_filter.mp (hF hn)).1
    exact ⟨p,q,(mem_product.mp hx).1,(mem_product.mp hx).2,rfl⟩
  choose! p q hp hq he using h
  refine ⟨F.image p ∪ F.image q,union_subset (image_subset_iff.mpr hp)
    (image_subset_iff.mpr hq),?_,?_⟩
  · exact (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans
      (by rw [hc,two_mul]))
  rw [← hc]
  apply card_le_card
  intro n hn
  have hmem := (mem_filter.mp (hF hn)).2
  rw [he n hn] at hmem ⊢
  exact mem_supported (mem_union_left _ (mem_image_of_mem p hn))
    (mem_union_right _ (mem_image_of_mem q hn)) hmem

theorem star {p : ℕ} (hpos : 0 < p) (hu : U ⊆ free D Y ∅) (h : P+M ≤ (neighbors E U p).card) :
    Rich E {p} (free D Y {p}) M (2*M) P := by
  intro Z hz
  have hm : M ≤ (neighbors E U p \ Z).card := by
    have := card_le_card_sdiff_add_card (s:=neighbors E U p) (t:=Z)
    omega
  -- Keep the center shared across all choices.
  obtain ⟨V,hv,hc⟩ := exists_subset_card_eq hm
  have hvu : V ⊆ U := hv.trans (sdiff_subset.trans (filter_subset ..))
  refine ⟨V.erase p,?_,(card_erase_le ..).trans (by omega),?_⟩
  · intro x hx
    have hx' := (mem_erase.mp hx).2
    have hxU := mem_free.mp (hu (hvu hx'))
    exact mem_sdiff.mpr ⟨mem_free.mpr ⟨hxU.1,hxU.2.1,mt mem_singleton.mp (mem_erase.mp hx).1⟩,
      (mem_sdiff.mp (hv hx')).2⟩
  have hx : V.image (p * ·) ⊆ supported E ({p} ∪ V.erase p) := by
    intro n hn
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
    have hq' : q ∈ ({p} : Finset ℕ) ∪ V.erase p := by
      by_cases e : q = p
      · exact mem_union_left _ (mem_singleton.mpr e)
      exact mem_union_right _ (mem_erase.mpr ⟨e,hq⟩)
    exact mem_supported (mem_union_left _ (mem_singleton_self _)) hq'
      (mem_filter.mp (mem_sdiff.mp (hv hq)).1).2
  have := card_le_card hx
  rwa [card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_left hpos he),hc] at this

end PrimePairs
