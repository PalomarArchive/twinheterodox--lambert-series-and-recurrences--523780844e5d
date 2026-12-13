module

public import PrimeClasses.Marks

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
open scoped Classical
open PrimeProducts (outside)
variable {ι : Type} {C : ι → Set ℕ}

def Covers (C : ι → Set ℕ) (U : Finset ι) (D Y : ℕ) (A : Finset ℕ) :=
  ∀ i, i ∉ U → ∀ p ∈ C i, D < p → p ≤ Y^2 → p ∈ A

def Good (A : Finset ℕ) (W q L : ℕ) :=
  (outside W q).card ≤ L ∧ ∀ p ∈ A, p.Coprime W → ¬p ∣ q

variable {U : Finset ι} {D Y L W q : ℕ} {A : Finset ℕ}

theorem Good.sub (h : Good A W q L) {n : ℕ} (hd : n ∣ q) (hq : q ≠ 0) : Good A W n L :=
  ⟨(card_le_card (filter_subset_filter _ (Nat.primeFactors_mono hd hq))).trans h.1,
    fun p hp hc hv => h.2 p hp hc (hv.trans hd)⟩

theorem Good.bound (h : Good A W q L) {E : Finset ℕ}
    (he : ∀ p ∈ q.primeFactors, p ∣ W → p ∈ E) :
    q.primeFactors.card ≤ L + E.card := by
  have hs : q.primeFactors ⊆ outside W q ∪ E := by
    intro p hp
    by_cases hv : p ∣ W
    · exact mem_union_right _ (he p hp hv)
    exact mem_union_left _ (mem_filter.mpr ⟨hp,hv⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_right h.1 _))

theorem Good.extra (h : Good A W q L) {r : ℕ} (hr : r ≠ 0)
    (he : ∀ p ∈ q.primeFactors, p ∣ W → p ∣ r) (i : ι) :
    counts C q i ≤ counts C r i + L := by
  have hs : factors C q i ⊆ factors C r i ∪ outside W q := by
    intro p hp
    obtain ⟨hq,hc⟩ := mem_filter.mp hp
    by_cases hv : p ∣ W
    · exact mem_union_left _ (mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,he p hq hv,hr⟩,hc⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hq,hv⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left h.1 _))

theorem Good.scarce (h : Good A W q L) (ha : Covers C U D Y A) (hq : q ≤ Y^2)
    (i : ι) (hi : i ∉ U) (p : ℕ) (hp : p ∈ factors C q i) (hd : D < p) : p ∣ W := by
  obtain ⟨hx,hc⟩ := mem_filter.mp hp
  obtain ⟨pp,hv,hn⟩ := Nat.mem_primeFactors.mp hx
  have hh := ha i hi p hc hd ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hv).trans hq)
  exact of_not_not fun hn' => h.2 p hh (pp.coprime_iff_not_dvd.mpr hn') hv

theorem monotone_counts {m n : ℕ} (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ n) (i : ι) : counts C m i ≤ counts C n i := by
  apply card_le_card
  apply filter_subset_filter
  intro p hp
  obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨pp,h p pp hd,hn⟩

end PrimeClasses
