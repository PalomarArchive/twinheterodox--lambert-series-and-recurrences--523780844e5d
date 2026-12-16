module

public import HigherLucas.Combination

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Polynomial


variable {k i : ℕ}

lemma erase_reflect {M : Type*} [CommMonoid M] (f g : ℕ → M)
    (he : ∀ j < 2*k, f j = g (2*k-1-j)) (hi : i < 2*k) :
    ∏ j ∈ (range (2*k)).erase i, f j =
      ∏ j ∈ (range (2*k)).erase (2*k-1-i), g j := by
  refine Finset.prod_bij' (fun j _ ↦ 2*k-1-j) (fun j _ ↦ 2*k-1-j) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [mem_erase, mem_range]
  · omega
  · omega
  · omega
  · omega
  · exact fun j hj ↦ he j hj.2

lemma top_flip (b : ℝ) (k A r : ℕ) :
    topPoly b⁻¹ k A r = topPoly b k A r := by
  unfold topPoly
  congr 1
  exact prod_congr rfl fun _ _ ↦ by rw [zeroPair,zeroPair,inv_inv,mul_comm]

lemma node_flip (b : ℝ) (hi : i < 2*k) :
    node b⁻¹ k i = node b k (2*k-1-i) := by
  rw [node,node,axis_reflect hi,inv_zpow,zpow_neg]

lemma entry_flip (b : ℝ) (A r s : ℕ) (hi : i < 2*k) :
    entry b⁻¹ k A r i s = entry b k A r (2*k-1-i) s := by
  unfold entry residue expansion
  rw [top_flip, node_flip b hi]
  have hh := erase_reflect
    (fun j ↦ seriesAt A (node b k (2*k-1-i)) (node b⁻¹ k j) ^ A)
    (fun j ↦ seriesAt A (node b k (2*k-1-i)) (node b k j) ^ A)
    (k:=k) (fun j hj ↦ by rw [node_flip b hj]) hi
  rw [hh]

lemma weight_flip (b : ℝ) (m r s : ℕ) (hi : i < k) :
    weight b⁻¹ m k r i s = other b m k r i s := by
  rw [weight, other, entry_flip b _ _ _ (by omega), show 2*k-1-(k+i)=k-1-i by omega]

end HigherLucas
