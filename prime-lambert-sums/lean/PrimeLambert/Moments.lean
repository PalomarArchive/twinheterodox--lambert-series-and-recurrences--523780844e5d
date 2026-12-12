module

public import PrimeLambert.Mean
public import PrimeLambert.Taylor

@[expose] public section
noncomputable section
namespace PrimeLambert
open Real Finset


theorem taylor_mean (s : Finset ℕ) (f : ℕ → ℝ) (u : ℝ) (n : ℕ) :
    avg s (fun i => approx n u (f i)) =
      ∑ k ∈ range (n+1), (iteratedDeriv k cos u / k.factorial) * moment s f k := by
  unfold approx
  rw [av_sum s _ (fun k i => (iteratedDeriv k cos u / k.factorial) * f i ^ k)]
  simp only [av_mul, moment]

theorem taylor_gap (s t : Finset ℕ) (f g : ℕ → ℝ) (u : ℝ) (n : ℕ) :
    |avg s (fun i => approx n u (f i)) - avg t (fun i => approx n u (g i))| ≤
      ∑ k ∈ range (n+1), gap s t f g k := by
  rw [taylor_mean, taylor_mean, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sub, abs_mul, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ k.factorial),
      gap, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (by simpa using mul_le_mul_of_nonneg_right (deriv_abs k u) (show (0:ℝ) ≤ (k.factorial : ℝ)⁻¹ by positivity)) (abs_nonneg _)

theorem av_rem (s : Finset ℕ) (f : ℕ → ℝ) (u : ℝ) (n : ℕ) (hn : Even (n+1)) :
    |avg s (fun i => cos (u + f i)) - avg s (fun i => approx n u (f i))| ≤
      ((n+1).factorial : ℝ)⁻¹ * moment s f (n+1) := by
  rw [← av_sub, moment, ← av_mul]
  apply (av_abs ..).trans
  apply av_le
  intro i _
  simpa only [hn.pow_abs] using cosine_remainder n u (f i)

theorem transfer (s t : Finset ℕ) (f g : ℕ → ℝ) (u : ℝ) (n : ℕ) (hn : Even (n+1)) :
    |avg s (fun i => cos (u + f i)) - avg t (fun i => cos (u + g i))| ≤
      (∑ k ∈ range (n+2), gap s t f g k) +
      2 * (((n+1).factorial : ℝ)⁻¹ * moment t g (n+1)) := by
  have h := av_rem s f u n hn
  have j := av_rem t g u n hn
  have b := taylor_gap s t f g u n
  have v := mul_le_mul_of_nonneg_left (le_abs_self (moment s f (n+1) - moment t g (n+1)))
    (show (0:ℝ) ≤ ((n+1).factorial : ℝ)⁻¹ by positivity)
  rw [sum_range_succ, gap]
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨j₁,j₂⟩ := abs_le.mp j
  obtain ⟨b₁,b₂⟩ := abs_le.mp b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end PrimeLambert
