module

public import LambertDigits.Rigidity
public import Mathlib.MeasureTheory.Group.AddCircle

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

theorem small_mass (μ ν : Measure UnitAddCircle) [IsFiniteMeasure μ] (hu : ν ≤ μ)
    (hv : ν ≤ volume) (n : ℕ) (hn : 0 < n) (ε : ℝ) (he : 0 < ε) :
    ν.real Set.univ ≤ 2*ε + (∫ u : UnitAddCircle, ‖n • u‖ ∂μ) / ε := by
  let := isFiniteMeasure_of_le μ hu
  let f := fun u : UnitAddCircle => n • u
  have hp : MeasurePreserving f volume volume := by
    simpa using Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle)
      (n:=(n:ℤ)) (by exact_mod_cast hn.ne')
  let B := Metric.closedBall (0:UnitAddCircle) ε
  have h₁ : ν.real (f ⁻¹' B) ≤ 2*ε := by
    have hvol : volume.real (f ⁻¹' B) ≤ 2*ε := by
      rw [hp.measureReal_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
        Measure.real,AddCircle.volume_closedBall,ENNReal.toReal_ofReal (by positivity)]
      exact min_le_right _ _
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (hv _)).trans hvol
  let S := {u : UnitAddCircle | ε ≤ ‖f u‖}
  have h₂ : ν.real S ≤ (∫ u : UnitAddCircle, ‖n • u‖ ∂μ) / ε := by
    apply (le_div_iff₀ he).mpr
    rw [mul_comm]
    have hc : Continuous (fun u => ‖f u‖) := (continuous_const_smul _).norm
    exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top μ S) (hu S))
      he.le).trans (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ε)
  have h : Set.univ ⊆ (f ⁻¹' B) ∪ S := by
    intro u _
    rcases le_total ‖f u‖ ε with hh|hh
    · left;change dist (f u) 0 ≤ ε; rwa [dist_zero_right]
    exact .inr hh
  exact (measureReal_mono h).trans ((measureReal_union_le ..).trans (add_le_add h₁ h₂))

theorem singular (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a)) :
    (law b a).MutuallySingular volume := by
  rw [Measure.mutuallySingular_iff_disjoint]
  intro ν hu hv
  let := isFiniteMeasure_of_le (law b a) hu
  suffices h : ν.real Set.univ = 0 by
    exact le_of_eq (Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (measure_ne_top ν _)).mp h))
  by_contra hn
  let ε := ν.real Set.univ / 4
  have he : 0 < ε := div_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)) (by norm_num)
  have ht := (mean_rigidity b a hb ha).div_const ε
  rw [zero_div] at ht
  obtain ⟨J,hJ⟩ := (ht.eventually_lt_const he).exists
  have hp : 0 < b^J.factorial-1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) (Nat.factorial_pos _).ne')
  have hh := small_mass _ _ hu hv _ hp ε he
  have heq : ν.real Set.univ = 4*ε := by unfold ε;ring
  linarith

end LambertDigits
