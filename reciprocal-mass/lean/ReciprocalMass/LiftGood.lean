module

public import ReciprocalMass.LiftCount

@[expose] public section
noncomputable section
namespace ReciprocalMass
open Finset Real Filter
open scoped Classical Topology

theorem square_sum (J : ℕ) :
    ∑ s ∈ Icc 1 J, (1:ℝ)/((s:ℝ)+1)^2 ≤ 1 := by
  calc
    _ ≤ ∑ s ∈ Ico 1 (J+1), (-(1:ℝ)/(↑(s+1:ℕ)) - -1/(s:ℝ)) := by
      rw [show Ico 1 (J+1) = Icc 1 J by ext i; simp only [mem_Ico,mem_Icc]; omega]
      refine sum_le_sum fun s hs => ?_
      have h : (0:ℝ) < s := by exact_mod_cast (show 0 < s from (mem_Icc.mp hs).1)
      rw [Nat.cast_succ]
      field_simp
      linarith
    _ = -(1:ℝ)/(↑(J+1:ℕ)) - -1/↑(1:ℕ) :=
      sum_Ico_sub (fun n : ℕ => -(1:ℝ)/n) (by omega)
    _ ≤ _ := by
      have h : 0 ≤ (1:ℝ)/↑(J+1:ℕ) := by positivity
      rw [neg_div,Nat.cast_one,div_one]
      linarith

namespace Record
variable {a : ℕ → ℤ} (r : Record a)

theorem most_good {J N : ℕ} (hJ : J ≤ N) :
    ∑ i ∈ range N, mark (¬ r.Good i J) ≤ (N:ℝ)/4 := by
  let bad (s i) := mark (8*r.P*(s+1)^2 < part r.p (r.lift i+s))
  calc
    _ ≤ ∑ i ∈ range N, ∑ s ∈ Icc 1 J, bad s i := by
      refine sum_le_sum fun i _ => ?_
      by_cases h : r.Good i J
      · rw [mark_no (not_not.mpr h)]
        exact sum_nonneg fun _ _ => mark_nn _
      rw [mark_yes h]
      unfold Good at h
      push Not at h
      obtain ⟨s,hs,hp,hh⟩ := h
      have hpos := r.P_pos
      have he : bad s i = 1 := mark_yes hh
      exact he.symm.le.trans (single_le_sum (f := fun s => bad s i) (fun _ _ => mark_nn _)
        (mem_Icc.mpr ⟨by omega,hs⟩))
    _ = _ := sum_comm
    _ ≤ (N:ℝ)/4 * ∑ s ∈ Icc 1 J, (1:ℝ)/((s:ℝ)+1)^2 := by
      rw [mul_sum]
      exact sum_le_sum fun s hs => r.rare_lift (mem_Icc.mp hs).2 hJ
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (square_sum J) (show 0 ≤ (N:ℝ)/4 by positivity)

theorem choose_good {J N : ℕ} (hJ : J ≤ N) (hN : 0 < N) {cost : ℕ → ℝ} {E : ℝ}
    (hn : ∀ i, 0 ≤ cost i) (he : 0 < E) (h : ∑ i ∈ range N, cost i ≤ N*E) :
    ∃ i < N, r.Good i J ∧ cost i ≤ 2*E := by
  by_contra! hc
  have hl : ∑ _i ∈ range N, 2*E ≤
      ∑ i ∈ range N, (cost i+ 2*E*mark (¬ r.Good i J)) := by
    apply sum_le_sum
    intro i hi
    by_cases hg : r.Good i J
    · rw [mark_no (not_not.mpr hg),mul_zero,add_zero]
      exact (hc _ (mem_range.mp hi) hg).le
    rw [mark_yes hg,mul_one]
    exact le_add_of_nonneg_left (hn i)
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,← mul_sum] at hl
  nlinarith [mul_le_mul_of_nonneg_left (r.most_good hJ) he.le,
    show (0:ℝ) < N*E by positivity]

end Record
end ReciprocalMass
