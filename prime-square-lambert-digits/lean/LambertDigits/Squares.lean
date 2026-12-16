module

public import LambertDigits.Wheel

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset

namespace Digits

theorem sum_squares {f : ℕ → ℝ} (hf : ∀ d, d ∉ squares → f d = 0) (N : ℕ) :
    (∑ d ∈ range (N^2+1), f d) = ∑ p ∈ (range (N+1)).filter Nat.Prime, f (p^2) := by
  let P := (range (N+1)).filter Nat.Prime
  have hs : P.image (fun p => p^2) ⊆ range (N^2+1) := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.pow_le_pow_left
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)) _))
  rw [← sum_subset hs, sum_image (Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0)).injOn]
  intro d hd h
  apply hf
  rintro ⟨p,hp,rfl⟩
  have he := Nat.le_of_lt_succ (mem_range.mp hd)
  have ha : p ≤ N := le_of_not_gt fun hlt =>
    he.not_gt (Nat.pow_lt_pow_left hlt (by decide : (2:ℕ) ≠ 0))
  exact h (mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha),hp⟩,rfl⟩)

theorem initial_estimate : (∑ d ∈ range (64^2+1), weight coeff d) ≤ 45/100 := by
  rw [sum_squares (f:=weight coeff) (fun d h => by simp [weight,coeff,selection,h]) 64]
  have he : ∀ p ∈ (range (64+1)).filter Nat.Prime,
      weight coeff (p^2) = 1/(p:ℝ)^2 := by
    intro p hp
    rw [square_weight,ite_eq_left (mem_filter.mp hp).2]
  rw [sum_congr rfl he,show (range (64+1)).filter Nat.Prime =
    {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} by decide]
  norm_num [sum_insert]

theorem prime_mass (J : ℕ) : (∑ d ∈ range J, weight coeff d) ≤ 47/100 := by
  refine (wt_sum.sum_le_tsum _ (fun i _ => wt_nonneg i)).trans ?_
  rw [← wt_sum.sum_add_tsum_nat_add (64^2+1)]
  exact (add_le_add initial_estimate (square_tail 64 (by decide))).trans (by norm_num)

end Digits
end LambertDigits
