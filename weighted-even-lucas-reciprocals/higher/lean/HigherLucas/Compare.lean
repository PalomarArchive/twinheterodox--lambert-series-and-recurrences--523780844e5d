module

public import HigherLucas.VectorBound

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Real

lemma height_lower {A r : ℝ} (hA : 1 ≤ A) :
    3*A/5 - 1/5 + 2*r/3 ≤ height A r := by
  unfold height
  apply add_le_add_left
  rw [le_div_iff₀ (by positivity : 0 < π^2)]
  have hp : π^2 < 10 := by nlinarith [pi_lt_d2,pi_pos]
  linarith [mul_le_mul_of_nonneg_left hp.le (show 0 ≤ 3*A/5 - 1/5 by linarith)]

lemma comparison {A r : ℝ} (hA : 1 ≤ A) (hr : 1 ≤ r) (hr' : r = 1 ∨ 2 ≤ r)
    (hc : cost A r < decay A r) :
    0 < directDecay A r ∧ decay A r / cost A r ≤ directDecay A r / directCost A r := by
  have hl := height_lower (r:=r) hA
  have ha : 0 < A := by linarith
  have hp : 3*A/5 ≤ height A r := by linarith
  have hC : 0 < cost A r := by unfold cost; linarith [sq_nonneg r]
  have hD : 0 < directCost A r := by unfold directCost; positivity
  have h0 : 0 ≤ height A r - 3*A/8 := by linarith
  have h1 : 0 ≤ directDecay A r * (height A r - 3*A/8) +
      directCost A r * (height A r - 7*A/8) := by
    by_cases h : 5*A/8 ≤ height A r
    · have h' : directCost A r ≤ directDecay A r := by
        unfold cost decay at hc
        unfold directCost directDecay
        linarith
      linarith only [mul_le_mul_of_nonneg_right h' h0,
        mul_nonneg hD.le (sub_nonneg.mpr h)]
    · have ht : 2 ≤ r := by
        rcases hr' with rfl|h'
        · unfold cost decay at hc
          linarith
        exact h'
      have hu : 20*r ≤ A := by linarith
      have hv : 11/9*directCost A r ≤ directDecay A r := by
        unfold directCost directDecay
        linarith only [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ r),
          mul_le_mul_of_nonneg_right ht ha.le, ha]
      linarith only [mul_le_mul_of_nonneg_right hv h0,
        mul_nonneg hD.le (sub_nonneg.mpr hp)]
  have hx : decay A r*directCost A r ≤ directDecay A r*cost A r := by
    unfold decay cost directCost directDecay at *
    linarith only [h1]
  exact ⟨pos_of_mul_pos_left ((mul_pos (hC.trans hc) hD).trans_le hx) hC.le,
    (div_le_div_iff₀ hC hD).mpr hx⟩

end HigherLucas
