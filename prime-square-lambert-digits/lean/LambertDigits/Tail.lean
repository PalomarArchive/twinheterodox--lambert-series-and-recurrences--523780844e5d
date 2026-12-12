module

public import LambertDigits.Rounding

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

theorem square_tail (L : ℕ) (hL : 0 < L) :
    (∑' d, weight coeff (d+(L^2+1))) ≤ 1/(L:ℝ) := by
  let f := fun i : ℕ => (i+L+1)^2-(L^2+1)
  have hh : ∀ i : ℕ, f i+(L^2+1) = (i+L+1)^2 := by
    intro i
    exact Nat.sub_add_cancel (Nat.pow_lt_pow_left (show L < i+L+1 by omega) (by decide : (2:ℕ) ≠ 0))
  have hi : Function.Injective f := by
    intro i j h
    have he : (i+L+1)^2 = (j+L+1)^2 := by rw [← hh,← hh,h]
    exact Nat.add_right_cancel (Nat.add_right_cancel ((Nat.pow_left_inj (by decide)).mp he))
  have hs : Function.support (fun d => weight coeff (d+(L^2+1))) ⊆ Set.range f := by
    intro d hd
    have hm : d+(L^2+1) ∈ squares := by
      by_contra h
      exact hd (by simp [weight,coeff,selection,h])
    obtain ⟨p,_,hp⟩ := hm
    have hv : L < p := by nlinarith
    refine ⟨p-(L+1),?_⟩
    apply Nat.add_right_cancel (m:=L^2+1)
    rw [hh,add_assoc _ L 1,Nat.sub_add_cancel hv]
    exact hp
  rw [← hi.tsum_eq hs]
  apply Real.tsum_le_of_sum_range_le (fun _ => wt_nonneg _)
  intro n
  let g := fun i : ℕ => 1 / ((i:ℝ)+L)
  have hv : ∀ i : ℕ, weight coeff (f i+(L^2+1)) ≤ g i - g (i+1) := by
    intro i
    rw [hh,weight,Nat.cast_pow]
    have h₁ : |(coeff ((i+L+1)^2):ℝ)| ≤ 1 := by unfold coeff selection;split <;> norm_num
    apply (div_le_div_of_nonneg_right h₁ (sq_nonneg _)).trans
    unfold g
    push_cast
    rw [show (i:ℝ)+1+L=i+L+1 by ring]
    field_simp
    linarith
  apply (sum_le_sum (fun i _ => hv i)).trans
  rw [sum_range_sub']
  exact (sub_le_self _ (show 0 ≤ g n by unfold g;positivity)).trans_eq (by simp [g])

theorem split_tail (J L : ℕ) (hL : 0 < L) (hJ : J ≤ L^2+1) :
    (∑' d, weight coeff (d+J)) ≤
      (∑ d ∈ range (L^2+1-J), weight coeff (d+J)) + 1/(L:ℝ) := by
  rw [← ((summable_nat_add_iff J).mpr wt_sum).sum_add_tsum_nat_add (L^2+1-J)]
  simp only [add_assoc _ (L^2+1-J) J,Nat.sub_add_cancel hJ]
  exact add_le_add le_rfl (square_tail L hL)

end LambertDigits
