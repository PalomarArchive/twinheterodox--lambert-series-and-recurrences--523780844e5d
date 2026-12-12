module

public import LambertDigits.Fractional
public import LambertDigits.AllBlocks

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

theorem integrable_fract (f : Ω → ℝ) (hf : Measurable f) :
    Integrable (fun x => Int.fract (f x)) uniform := by
  apply Integrable.of_bound hf.fract.aestronglyMeasurable 1
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

theorem fractional_shift (a : ℕ → ℤ) (ha : Summable (weight a)) :
    ∀ᵐ x ∂uniform, part 2 a (step+x) = Int.fract (2 * part 2 a x) := by
  filter_upwards [point_shift 2 a le_rfl ha] with x hx
  have hc : ((part 2 a (step+x) : ℝ):UnitAddCircle) =
      ((Int.fract (2 * part 2 a x) : ℝ):UnitAddCircle) := by
    unfold part
    rw [AddCircle.coe_fract,AddCircle.coe_fract,two_mul,AddCircle.coe_add,AddCircle.coe_fract]
    rw [two_smul] at hx
    exact hx
  have hi : ∀ y : ℝ, Int.fract y ∈ Set.Ico 0 (0+(1:ℝ)) :=
    fun y => ⟨Int.fract_nonneg _,by rw [zero_add];exact Int.fract_lt_one y⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (hi _) (hi _)).mp hc

theorem binary_mean (a : ℕ → ℤ) (ha : Summable (weight a)) :
    probability 2 a 1 1 = ∫ x, part 2 a x ∂uniform := by
  let S := Set.Ico (leftEnd 2 1 1) (leftEnd 2 1 (1+1))
  let V := part 2 a
  have hs : MeasurableSet (V ⁻¹' S) := (measurable_part _ _) measurableSet_Ico
  have hi : Integrable V uniform := integrable_fract _ (measurable_sum _ _)
  have hd : Integrable (fun x => Int.fract (2 * V x)) uniform :=
    integrable_fract _ (measurable_const.mul (measurable_part _ _))
  have hh : (V ⁻¹' S).indicator (1 : Ω → ℝ) = fun x => 2 * V x - Int.fract (2 * V x) := by
    funext x
    have hu : 0 ≤ V x := Int.fract_nonneg _
    have hv : V x < 1 := Int.fract_lt_one _
    have hw : x ∈ V ⁻¹' S ↔ 1/2 ≤ V x := by
      change V x ∈ Set.Ico _ _ ↔ _
      norm_num [leftEnd,hv]
    by_cases hx : 1/2 ≤ V x
    · rw [Set.indicator_of_mem (hw.mpr hx),Pi.one_apply,Int.self_sub_fract,
        show ⌊2 * V x⌋ = 1 from Int.floor_eq_iff.mpr (by push_cast;constructor <;> linarith)]
      simp
    rw [Set.indicator_of_notMem (mt hw.mp hx),Int.self_sub_fract,
      Int.floor_eq_zero_iff.mpr (show 2 * V x ∈ Set.Ico 0 1 from ⟨by linarith,by linarith⟩)]
    simp
  rw [← part_probability 2 a 1 1 le_rfl (by decide),Measure.real,
    Measure.map_apply (measurable_part _ _) measurableSet_Ico]
  change uniform.real (V ⁻¹' S) = ∫ x, V x ∂uniform
  rw [← integral_indicator_one hs,hh,integral_sub (hi.const_mul 2) hd,integral_const_mul,
    ← integral_congr_ae (fractional_shift a ha),integral_add_left_eq_self (part 2 a) step]
  unfold V
  ring

end LambertDigits
