module

public import LambertDigits.Grid
public import LambertDigits.Tail

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

def wrap (q z : ℝ) : ℝ := if 1-q ≤ Int.fract z then 1 else 0

theorem fractional_error (u z q : ℝ) (hz : z ≤ u) (hq : 0 < q) :
    Int.fract z - wrap q z - (u-z)/q ≤ Int.fract u ∧
    Int.fract u ≤ Int.fract z + (u-z) := by
  have hn : 0 ≤ (u-z)/q := div_nonneg (sub_nonneg.mpr hz) hq.le
  have hs : Int.fract z < 1 := Int.fract_lt_one _
  have hp : 0 ≤ Int.fract u := Int.fract_nonneg _
  constructor
  · unfold wrap
    split
    · linarith
    by_cases he : q ≤ u-z
    · linarith [(le_div_iff₀ hq).mpr (show 1*q ≤ u-z by linarith)]
    have h := Int.fract_eq_self.mpr (show 0 ≤ Int.fract z + (u-z) ∧ Int.fract z + (u-z) < 1
      from ⟨add_nonneg (Int.fract_nonneg _) (sub_nonneg.mpr hz),by linarith⟩)
    rw [Int.fract_fract_add,add_sub_cancel] at h
    linarith
  have h := Int.fract_add_le z (u-z)
  rw [add_sub_cancel] at h
  have he : 0 ≤ (⌊u-z⌋:ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (sub_nonneg.mpr hz)
  linarith [Int.fract_add_floor (u-z)]

theorem enclosure (k J : ℕ) (q : ℝ) (hq : 0 < q) :
    let U := randomSum 2 coeff
    let Z := grid k J
    let R := ∫ x, U x - Z x ∂uniform
    let v := ∫ x, Int.fract (Z x) ∂uniform
    let w := ∫ x, wrap q (Z x) ∂uniform
    v - w - R/q ≤ probability 2 coeff 1 1 ∧ probability 2 coeff 1 1 ≤ v + R := by
  intro U Z R v w
  have hr : Integrable (fun x => U x - Z x) uniform := full_mean.1.sub (grid_integrable _ _)
  have hu : Integrable (fun x => Int.fract (U x)) uniform := integrable_fract _ (measurable_sum _ _)
  have hm : Measurable Z :=
    by
      have hc : Continuous (finiteSum 2 coeff J) :=
        continuous_finsetSum _ fun d _ => term_continuous _ _ d
      have hh : Continuous (grid k J) := by
        rw [show grid k J = _ from funext (grid_eq k J)]
        exact hc.sub ((hc.comp ((continuous_const (y:=k • step)).add continuous_id)).div_const _)
      exact hh.measurable
  have hv := integrable_fract Z hm
  have hw : Integrable (fun x => wrap q (Z x)) uniform := by
    have h : Measurable (fun x => wrap q (Z x)) :=
      Measurable.ite (measurableSet_le measurable_const hm.fract) measurable_const measurable_const
    apply Integrable.of_bound h.aestronglyMeasurable 1
    apply ae_of_all
    intro x
    unfold wrap
    split <;> norm_num
  rw [binary_mean coeff wt_sum]
  have he := (grid_below k J).mono (fun x hx => fractional_error (U x) (Z x) q hx hq)
  have h₁ := integral_mono_ae ((hv.sub hw).sub (hr.div_const q)) hu (he.mono (fun _ h => h.1))
  have h₂ := integral_mono_ae hu (hv.add hr) (he.mono (fun _ h => h.2))
  rw [integral_sub' (hv.sub hw) (hr.div_const q),integral_sub' hv hw,integral_div] at h₁
  rw [integral_add' hv hr] at h₂
  exact ⟨h₁,h₂⟩

end LambertDigits
