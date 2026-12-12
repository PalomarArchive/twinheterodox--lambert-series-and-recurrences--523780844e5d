module

public import LambertDigits.Enclosure

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

def cut : ℕ := 12000^2+1

def massMean (J : ℕ) : ℝ :=
  average J.factorial (fun n => Int.fract (rounded 14 J n))

def wrapMean (J : ℕ) : ℝ :=
  average J.factorial (fun n => wrap (682/16384) (rounded 14 J n))

theorem propagation (J L : ℕ) (hL : 0 < L) (hJ : J ≤ L^2+1)
    (P T : ℝ) (hp : ∑ d ∈ range J, weight coeff d ≤ P)
    (ht : ∑ d ∈ range (L^2+1-J), weight coeff (d+J) ≤ T) :
    let η := P/2^14 + T + 1/L
    massMean J - wrapMean J - η/(682/16384) ≤ probability 2 coeff 1 1 ∧
    probability 2 coeff 1 1 ≤ massMean J + η := by
  intro η
  have he : (∫ x, randomSum 2 coeff x - grid 14 J x ∂uniform) ≤ η := by
    rw [grid_error]
    unfold η
    rw [add_assoc]
    exact add_le_add (div_le_div_of_nonneg_right hp (by positivity))
      ((split_tail J L hL hJ).trans (add_le_add ht le_rfl))
  have h := enclosure 14 J (682/16384) (by norm_num)
  dsimp only at h
  rw [grid_average 14 J Int.fract,grid_average 14 J (wrap _)] at h
  exact ⟨(sub_le_sub_left (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 682/16384))
    _).trans h.1,h.2.trans (add_le_add le_rfl he)⟩

theorem prime_bounds
    (hp : ∑ d ∈ range cut, weight coeff d ≤ 1/2)
    (ht : ∑ d ∈ range (500000^2+1-cut), weight coeff (d+cut) ≤ 558038040/2^46)
    (hm : 443929954002424257/(16384*2^46) ≤ massMean cut ∧
      massMean cut ≤ 443929954002424257/(16384*2^46) + 11623950/2^46)
    (hw : wrapMean cut ≤ 46017897314/2^46 + 11623950/2^46) :
    383422/1000000 ≤ probability 2 coeff 1 1 ∧ probability 2 coeff 1 1 ≤ 385089/1000000 := by
  obtain ⟨hl,hu⟩ := propagation cut 500000 (by decide) (by decide) _ _ hp ht
  constructor
  · linarith only [hl,hm.1,hw]
  · linarith only [hu,hm.2]

end LambertDigits
