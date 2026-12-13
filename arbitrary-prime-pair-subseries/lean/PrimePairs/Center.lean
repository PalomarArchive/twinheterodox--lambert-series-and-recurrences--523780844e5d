module

public import PrimePairs.Supply

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

variable {D Y M P : ℕ} {E : Set ℕ}

def needed (D M P : ℕ) := M + (D+1+P)^2 + (D+1+P)*(P+M)

/-- Either many edges survive all deletions, or there is a common center
with enough available neighbors. -/
theorem center (h : Graph E) (hp : needed D M P ≤ ((Iic Y).filter (· ∈ E)).card) :
    ∃ G ⊆ pool Y, G.card ≤ 1 ∧ Rich E G (free D Y G) M (2*M) P := by
  by_cases hc : ∀ Z : Finset ℕ, Z.card ≤ P → M ≤ weight E (free D Y ∅ \ Z)
  · refine ⟨∅,empty_subset _,by simp,?_⟩
    intro Z hz
    obtain ⟨V,hv,ht,hw⟩ := thin _ _ (hc Z hz)
    exact ⟨V,hv,ht,by simpa using hw⟩
  push Not at hc
  obtain ⟨Z,hz,hw⟩ := hc
  let X := pool Y ∩ (Iic D ∪ Z)
  let U := free D Y ∅ \ Z
  have hx : X.card ≤ D+1+P := by
    apply le_trans (card_le_card (inter_subset_right (s₁:=pool Y) (s₂:=Iic D ∪ Z)))
    exact (card_union_le ..).trans (Nat.add_le_add (by simp) hz)
  have he : pool Y ⊆ U ∪ X := by
    intro x h
    by_cases hm : x ∈ Iic D ∪ Z
    · exact mem_union_right _ (mem_inter.mpr ⟨h,hm⟩)
    simp only [mem_union,not_or] at hm
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨h,hm.1⟩,notMem_empty _⟩,hm.2⟩)
  have hw' := (hp.trans (population h Y)).trans
    ((weight_mono E he).trans (add_weight E U X))
  have hh : ∃ p ∈ X, P+M ≤ (neighbors E U p).card := by
    by_contra! hn
    have hsum := sum_le_card_nsmul X (fun p => (neighbors E U p).card) (P+M)
      (fun p h => (hn p h).le)
    rw [smul_eq_mul] at hsum
    have hs := hsum.trans (Nat.mul_le_mul_right _ hx)
    have hsq := Nat.pow_le_pow_left hx 2
    change weight E U < M at hw
    unfold needed at hw'
    omega
  obtain ⟨p,hp',hl⟩ := hh
  have hmem := (mem_inter.mp hp').1
  exact ⟨{p},singleton_subset_iff.mpr hmem,by simp,
    star (pool_primes Y p hmem).pos sdiff_subset hl⟩

end PrimePairs
