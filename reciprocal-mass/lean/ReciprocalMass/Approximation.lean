module

public import ReciprocalMass.Decay

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve.Reading
open Finset Real Filter Scale
open scoped Classical Topology

variable (A : Reading) {b C : ℕ}

theorem predicted (b : ℕ) :
    HasSum (fun i : ℕ => (contribution A.coeff (A.target (i+1)):ℝ) / (b:ℝ)^(i+1))
      (preview A.coeff b A.d A.J) := by
  unfold preview
  convert hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := range A.J)
    (f := fun i : ℕ => (contribution A.coeff (A.target (i+1)):ℝ) / (b:ℝ)^(i+1)) ?_ using 1
  · apply sum_congr rfl
    intro i hi
    simp [readDigit,target,show i+1 ≤ A.J from mem_range.mp hi]
  · intro i hi
    have h : ¬i+1 ≤ A.J := fun h => hi (mem_range.mpr h)
    simp [target,h,contribution]

theorem partial_error (hb : 2 ≤ b) (ha : ∀ d, |A.coeff d| ≤ C) (hH : 10*A.t ≤ A.H)
    (hP : A.P * exp (-(A.J:ℝ)/4) ≤ A.δ) (s : Finset ℕ) :
    A.count A.site (fun n => |∑ i ∈ s, A.difference b n i|) ≤
      A.base * (40*C*A.C*A.δ) * totalKernel := by
  have h₀ := A.base_pos
  have h₁ := A.δnn
  have h₂ := A.const
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (kernel_sum.sum_le_tsum s (fun i _ => kernel_nn i)) (by positivity))
  unfold Window.count
  refine le_trans (sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left
    (abs_sum_le_sum_abs (fun i => A.difference b n i) s) (mark_nn _))) ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun i _ => A.weighted hb ha hH hP i

theorem approximate {ε : ℝ} (hb : 2 ≤ b) (ha : ∀ d, |A.coeff d| ≤ C)
    (hw : AllWhole b (contribution A.coeff)) (hH : 10*A.t ≤ A.H)
    (hP : A.P * exp (-(A.J:ℝ)/4) ≤ A.δ) (he : 0 < ε)
    (hδ : 40*C*A.C*A.δ*totalKernel < ε/2) :
    close A.coeff b A.d A.J ε := by
  unfold AllWhole Whole at hw
  choose k hk using hw
  let err (n : ℕ) := |(k n:ℝ) - preview A.coeff b A.d A.J|
  have ht : Tendsto (fun s : Finset ℕ =>
      A.count A.site (fun n => |∑ i ∈ s, A.difference b n i|))
      atTop (𝓝 (A.count A.site err)) := by
    apply tendsto_finsetSum
    intro n _
    have h : HasSum (A.difference b n) ((k n:ℝ)-preview A.coeff b A.d A.J) :=
      (hk n).sub (A.predicted b)
    exact Tendsto.const_mul _ (Tendsto.abs h)
  have hbound := le_of_tendsto ht (Eventually.of_forall (A.partial_error hb ha hH hP))
  by_contra hn
  have hmin : A.count A.site 1 * ε ≤ A.count A.site err := by
    unfold Window.count
    rw [sum_mul]
    refine sum_le_sum fun n _ => ?_
    simp only [Pi.one_apply,mul_one]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt fun he' => hn ⟨k n,he'⟩) (mark_nn _)
  have h := ((mul_le_mul_of_nonneg_right (A.survivors A.site) he.le).trans hmin).trans hbound
  linarith only [h,mul_lt_mul_of_pos_left hδ A.base_pos]

end ReciprocalMass.Sieve.Reading
