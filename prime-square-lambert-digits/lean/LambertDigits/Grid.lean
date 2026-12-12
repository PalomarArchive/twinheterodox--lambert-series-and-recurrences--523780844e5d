module

public import LambertDigits.Rounding

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

theorem finite_int (J : ℕ) : Integrable (finiteSum 2 coeff J) uniform :=
  (show Continuous (finiteSum 2 coeff J) from
    continuous_finsetSum _ fun d _ => term_continuous _ _ d).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem grid_eq (k J : ℕ) (x : Ω) :
    grid k J x = finiteSum 2 coeff J x - finiteSum 2 coeff J (k • step+x) / 2^k := by
  unfold grid finiteSum
  rw [sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← rotate_phase,← Int.self_sub_fract]
  field_simp

theorem grid_integrable (k J : ℕ) : Integrable (grid k J) uniform := by
  have hc : Continuous (finiteSum 2 coeff J) :=
    continuous_finsetSum _ fun d _ => term_continuous _ _ d
  have h : Continuous (grid k J) := by
    rw [show grid k J = _ from funext (grid_eq k J)]
    exact hc.sub ((hc.comp ((continuous_const (y:=k • step)).add continuous_id)).div_const _)
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem grid_below (k J : ℕ) : grid k J ≤ᵐ[uniform] randomSum 2 coeff := by
  filter_upwards [random_convergence 2 coeff le_rfl wt_sum] with x hx
  rw [grid_eq]
  have hn : ∀ y, 0 ≤ finiteSum 2 coeff J y :=
    fun _ => sum_nonneg fun d _ => (unit_interval d _).1
  exact (sub_le_self _ (div_nonneg (hn _) (by positivity))).trans
    (hx.sum_le_tsum _ (fun d _ => (unit_interval d _).1))

theorem grid_error (k J : ℕ) :
    (∫ x, randomSum 2 coeff x - grid k J x ∂uniform) =
      (∑ d ∈ range J, weight coeff d) / 2^k + ∑' d, weight coeff (d+J) := by
  have hc : Continuous (finiteSum 2 coeff J) :=
    continuous_finsetSum _ fun d _ => term_continuous _ _ d
  have hi : Integrable (fun x => finiteSum 2 coeff J (k • step+x)) uniform :=
    (hc.comp ((continuous_const (y:=k • step)).add continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : ∀ d ∈ range J, Integrable (randomTerm 2 coeff d) uniform :=
    fun d _ => (term_continuous _ _ d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub full_mean.1 (grid_integrable _ _),full_mean.2,
    show grid k J = _ from funext (grid_eq k J),
    integral_sub (finite_int J) (hi.div_const _),integral_div,
    integral_add_left_eq_self (finiteSum 2 coeff J) (k • step),← wt_sum.sum_add_tsum_nat_add J]
  unfold finiteSum
  rw [integral_finsetSum _ hj]
  simp_rw [coord_mean]
  ring

theorem grid_average (k J : ℕ) (f : ℝ → ℝ) :
    (∫ x, f (grid k J x) ∂uniform) =
      average J.factorial (fun n => f (rounded k J n)) := by
  have hJ := Nat.factorial_pos J
  unfold average
  rw [← integrate_residue J.factorial hJ (fun n => f (rounded k J n))]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  apply congrArg f
  unfold grid rounded
  apply sum_congr rfl
  intro d hd
  by_cases hh : d=0
  · simp [hh,randomTerm,phase]
  have he := compatible_mod d J.factorial (by omega) hJ
    (Nat.dvd_factorial (by omega) (mem_range.mp hd).le) x
  rw [randomTerm,← he,phase_period]

end LambertDigits
