module

public import HigherLucas.Double

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Real


def combination (b : ℝ) (m s : ℕ) :=
  (∑ i ∈ range m, (numerator s i : ℝ) * value b (i+1)) / (s.factorial:ℝ)

def wave (b : ℝ) (s i : ℕ) :=
  (-1:ℝ)^i * (kernel s (b⁻¹^(2*i+1)) - 1 + kernel s (b^(2*i+1)))

variable {q b : ℝ} {s m : ℕ}

lemma expand_at (hq : 0 < q) (hq' : q < 1) (hs : s ≤ 2*m) (l : ℕ) :
    (∑ i ∈ range m, (numerator s i : ℝ) * ∑' j : ℕ, doubleTerm q (2*i+1) (l,j)) =
      (s.factorial:ℝ) * wave q⁻¹ s l := by
  have hz : ‖q^(2*l+1)‖ < 1 := by
    rw [norm_pow,Real.norm_eq_abs,abs_of_pos hq]
    exact pow_lt_one₀ hq.le hq' (by omega)
  have K := (kernel_expansion m s hs hz (by positivity)).mul_left ((-1:ℝ)^l)
  have H : HasSum
      (fun n ↦ ∑ i ∈ range m, (numerator s i : ℝ) * doubleTerm q (2*i+1) (l,n))
      (∑ i ∈ range m, (numerator s i : ℝ) * ∑' j : ℕ, doubleTerm q (2*i+1) (l,j)) :=
    hasSum_sum fun i _ ↦ ((double_abs hq hq' (2*i+1)).prod_factor l).hasSum.mul_left _
  rw [← H.tsum_eq, wave, inv_inv,inv_pow,mul_left_comm,← K.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold doubleTerm
  dsimp
  ring

theorem wave_sum (hb : 1 < b) (hs : s ≤ 2*m) :
    HasSum (wave b s) (combination b m s) := by
  have hq := inv_pos.mpr (zero_lt_one.trans hb)
  have hq' := inv_lt_one_of_one_lt₀ hb
  have H : HasSum (fun l ↦ ∑ i ∈ range m, (numerator s i : ℝ) *
      ∑' j : ℕ, doubleTerm b⁻¹ (2*i+1) (l,j))
      (∑ i ∈ range m, (numerator s i : ℝ)*value (b⁻¹)⁻¹ (i+1)) :=
    hasSum_sum fun i _ ↦ (weight_expansion hq hq' i).mul_left _
  have hf : (s.factorial:ℝ) ≠ 0 := by positivity
  simpa only [expand_at hq hq' hs,inv_inv,mul_div_cancel_left₀ _ hf,combination] using
    H.div_const (s.factorial:ℝ)

end HigherLucas
