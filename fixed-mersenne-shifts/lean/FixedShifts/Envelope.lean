module
public import FixedShifts.Readout
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open Filter Topology
def envelope (j : ℕ) := (3*(j:ℝ) + 2*2^(j/2)) * unitAt j

theorem envelope_sum : Summable envelope := by
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1
    (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left (3:ℝ)
  have h₂ := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).mul_left (2:ℝ)
  apply Summable.of_nonneg_of_le (fun i => show 0 ≤ envelope i by unfold envelope unitAt; positivity) _
    (h₁.add h₂)
  intro i
  have hp : (2:ℝ)^(i/2) ≤ (3/2)^i := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ (0:ℕ))).mp
    rw [← pow_mul,← pow_mul,mul_comm i,pow_mul (3/2:ℝ)]
    exact le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.div_mul_le_self _ _))
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ (3/2)^2) i)
  have he : (3/4:ℝ)^i = (3/2)^i * unitAt i := by
    rw [show (3/4:ℝ)=3/2*(1/2) by norm_num,mul_pow,unitAt,div_pow (1:ℝ),one_pow]
  rw [envelope,add_mul,pow_one,he,show (1/2:ℝ)^i = unitAt i by simp [unitAt]]
  have := unit_pos i
  simp only [← mul_assoc]
  gcongr

theorem Trial.enveloped {x : ℝ} (R : Trial x) {y : ℕ} (hy : R.Test y) (j : ℕ) :
    ‖R.term y j‖ ≤ envelope (j+1) := by
  have h : (R.corrected y (j+1):ℝ) ≤ 3*↑(j+1:ℕ) + 2*2^((j+1)/2) := by
    rcases le_or_gt (j+1) (depth R.k) with h|h
    · have hw := R.short_count hy (Finset.mem_Icc.mpr ⟨Nat.succ_pos j,h⟩)
      exact le_add_of_le_of_nonneg (by exact_mod_cast hw) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast R.long_count hy h)
  rw [Real.norm_of_nonneg (show 0 ≤ R.term y j from
    mul_nonneg (Nat.cast_nonneg _) (unit_pos _).le)]
  exact mul_le_mul_of_nonneg_right h (unit_pos _).le

theorem unit_zero : Tendsto unitAt atTop (𝓝 0) := by
  unfold unitAt; simpa [div_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))

end FixedShifts.Screen
