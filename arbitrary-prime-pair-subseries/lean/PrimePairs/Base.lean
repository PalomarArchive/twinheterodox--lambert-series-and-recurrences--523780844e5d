module

public import PrimePairs.Construction
public import PrimePairs.Marks

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

variable {G : Finset ℕ} {D p Y : ℕ}

def smallCenter (D : ℕ) (G : Finset ℕ) := ∏ p ∈ G.filter (· ≤ D), p
def bigCenter (D : ℕ) (G : Finset ℕ) := ∏ p ∈ G.filter (D < ·), p
def base (D : ℕ) (G : Finset ℕ) := D.factorial * bigCenter D G

theorem primeSet.dvd (hg : primeSet G) (hp : p.Prime) : p ∣ ∏ q ∈ G, q ↔ p ∈ G := by
  refine ⟨fun hd => ?_,fun hm => dvd_prod_of_mem id hm⟩
  by_contra hn
  exact (hp.coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mpr fun q hq =>
    (Nat.coprime_primes hp (hg q hq)).mpr (by rintro rfl;contradiction))) hd

theorem center_size (hg : primeSet G) (hc : G.card ≤ 1) (hd : 0 < D) :
    0 < smallCenter D G ∧ smallCenter D G ≤ D := by
  refine ⟨prod_pos fun p hp => (hg p (mem_filter.mp hp).1).pos,?_⟩
  exact (prod_le_pow_card _ _ D (fun p hp => (mem_filter.mp hp).2)).trans
    ((Nat.pow_le_pow_right hd ((card_filter_le ..).trans hc)).trans_eq (pow_one _))

theorem base_pos (D : ℕ) (hg : primeSet G) : 0 < base D G :=
  Nat.mul_pos (Nat.factorial_pos _) (prod_pos fun p hp => (hg p (mem_filter.mp hp).1).pos)

theorem base_dvd (hg : primeSet G) (hp : p.Prime) : p ∣ base D G ↔ p ≤ D ∨ p ∈ G := by
  rw [base,hp.dvd_mul,hp.dvd_factorial,bigCenter,
    (hg.sub (filter_subset _ _)).dvd hp,mem_filter]
  by_cases hl : p ≤ D
  · simp [hl]
  simp [hl,lt_of_not_ge hl]

theorem free_clean (hg : primeSet G) (hp : p ∈ free D Y G) : p.Coprime (base D G) := by
  obtain ⟨⟨_,pr⟩,hd,hn⟩ := mem_free.mp hp
  exact pr.coprime_iff_not_dvd.mpr fun h => ((base_dvd hg pr).mp h).elim hd.not_ge hn

/-- Prescribe the small factors of the signal without paying for the size
of an arbitrarily large common prime in the other retained positions. -/
theorem base_residue (hg : primeSet G) (D k : ℕ) :
    ∃ a, ∀ n, n ≡ a [MOD base D G] →
      (n+k ≡ smallCenter D G [MOD D.factorial]) ∧ ∀ p ∈ G, p ∣ n+k := by
  have hc : (bigCenter D G).Coprime D.factorial := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    exact (hg p hm).coprime_iff_not_dvd.mpr fun h => hd.not_ge ((hg p hm).dvd_factorial.mp h)
  obtain ⟨y,hy,hb⟩ := Nat.chineseRemainder hc.symm (smallCenter D G) 0
  let M := base D G
  have hn := Nat.modEq_zero_iff_dvd.mpr (PrimeProducts.mod_neg k M (base_pos D hg))
  refine ⟨y + (M - k%M),?_⟩
  intro n h
  have he : n+k ≡ y [MOD M] := by
    have ht := h.add_right k
    rw [add_assoc] at ht
    exact ht.trans ((hn.add_left y).trans (by rw [add_zero]))
  have hs := (he.of_dvd (show D.factorial ∣ M from dvd_mul_right ..)).trans hy
  refine ⟨hs,fun p hp => ?_⟩
  by_cases hl : p ≤ D
  · exact (hs.dvd_iff ((hg p hp).dvd_factorial.mpr hl)).mpr
      (dvd_prod_of_mem id (mem_filter.mpr ⟨hp,hl⟩))
  have hh := (he.of_dvd (show bigCenter D G ∣ M from dvd_mul_left ..)).trans hb
  exact (show p ∣ bigCenter D G from dvd_prod_of_mem id (mem_filter.mpr
    ⟨hp,lt_of_not_ge hl⟩)).trans (Nat.modEq_zero_iff_dvd.mp hh)

end PrimePairs
