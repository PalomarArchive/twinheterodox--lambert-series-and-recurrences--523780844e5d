module

public import LambertDigits.Estimate

@[expose] public section
noncomputable section
namespace LambertDigits
open MeasureTheory

open Digits

theorem prime_bounds :
    383422/1000000 ≤ probability 2 coeff 1 1 ∧ probability 2 coeff 1 1 ≤ 385089/1000000 := by
  have he : (∫ x, randomSum 2 coeff x - grid 14 cutoff x ∂uniform) ≤
      (47/100)/2^14 + 1/110000 := by
    rw [grid_error]
    exact add_le_add (div_le_div_of_nonneg_right (prime_mass cutoff) (by norm_num)) prime_tail
  have h := enclosure 14 cutoff (465/16384) (by norm_num)
  dsimp only at h
  constructor
  · linarith only [h.1,he,mean_lower]
  · linarith only [h.2,he,mean_upper]

end LambertDigits
