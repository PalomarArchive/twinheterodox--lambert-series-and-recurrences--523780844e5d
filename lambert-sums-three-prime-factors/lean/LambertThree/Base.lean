module

public import LambertThree.Marks
public import LambertThree.Obstruction

@[expose] public section
noncomputable section
namespace LambertThree
open Finset PrimePairs
open scoped Classical

variable {D p : ℕ} {G : Finset ℕ}

def modulusBase (D : ℕ) (G : Finset ℕ) := (base D G)^3
def centerValue (D : ℕ) (G : Finset ℕ) := (smallCenter D G)^3

theorem center_size (hg : primeSet G) (hc : G.card ≤ 2) (hd : 0 < D) :
    0 < centerValue D G ∧ centerValue D G ≤ D^6 := by
  have hv : 0 < smallCenter D G := prod_pos fun p hp => (hg p (mem_filter.mp hp).1).pos
  have he : smallCenter D G ≤ D^2 := (prod_le_pow_card _ _ D
    (fun p hp => (mem_filter.mp hp).2)).trans (Nat.pow_le_pow_right hd ((card_filter_le ..).trans hc))
  exact ⟨pow_pos hv _,(Nat.pow_le_pow_left he 3).trans_eq (pow_mul D 2 3).symm⟩

theorem base3_pos (D : ℕ) (hg : primeSet G) : 0 < modulusBase D G := pow_pos (base_pos D hg) _
theorem base3_dvd (D : ℕ) (G : Finset ℕ) : base D G ∣ modulusBase D G :=
  dvd_pow_self _ (by decide : 3 ≠ 0)

theorem base3_residue (hg : primeSet G) (D k : ℕ) :
    ∃ a, ∀ n, n ≡ a [MOD modulusBase D G] →
      (n+k ≡ centerValue D G [MOD D.factorial]) ∧ ∀ p ∈ G, p^3 ∣ n+k := by
  obtain ⟨z,hz⟩ := base_residue hg D k
  obtain ⟨hz',hgp⟩ := hz z (Nat.ModEq.refl _)
  let M := modulusBase D G
  let y := (z+k)^3
  have hn := Nat.modEq_zero_iff_dvd.mpr (PrimeProducts.mod_neg k M (base3_pos D hg))
  refine ⟨y+(M-k%M),?_⟩
  intro n h
  have he : n+k ≡ y [MOD M] := by
    have ht := h.add_right k
    rw [add_assoc] at ht
    exact ht.trans ((hn.add_left y).trans (by rw [add_zero]))
  refine ⟨(he.of_dvd ((dvd_mul_right ..).trans (base3_dvd ..))).trans (hz'.pow 3),?_⟩
  intro p hp
  have hd := (base_dvd (D:=D) hg (hg p hp)).mpr (Or.inr hp)
  exact (he.dvd_iff (pow_dvd_pow_of_dvd hd 3)).mpr (pow_dvd_pow_of_dvd (hgp p hp) 3)

end LambertThree
