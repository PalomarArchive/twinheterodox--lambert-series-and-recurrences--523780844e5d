module

public import LambertDigits.Fractional
public import LambertDigits.Singular

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

theorem cdf (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b)
    (he : ∀ h m : ℕ, m < b^h → probability b a h m = 1/(b:ℝ)^h)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) :
    (uniform.map (part b a)).real (Set.Iic t) = t := by
  let μ := uniform.map (part b a)
  by_contra hn
  have hpos : 0 < |μ.real (Set.Iic t)-t| := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨h,hh⟩ := exists_pow_lt_of_lt_one hpos (show (b:ℝ)⁻¹ < 1 from
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < b by omega)))
  rw [inv_pow,← one_div] at hh
  let m := ⌊t*(b:ℝ)^h⌋₊
  have hp : 0 < (b:ℝ)^h := by positivity
  have hm : m < b^h := (Nat.floor_lt (by positivity)).mpr (by
    rw [Nat.cast_pow];exact mul_lt_of_lt_one_left hp ht')
  have h₁ : leftEnd b h m ≤ t := (div_le_iff₀ hp).mpr (Nat.floor_le (by positivity))
  have h₂ : t < leftEnd b h (m+1) := (lt_div_iff₀ hp).mpr (by
    rw [Nat.cast_add,Nat.cast_one];exact Nat.lt_floor_add_one _)
  have hi : leftEnd b h m ≤ μ.real (Set.Iic t) := by
    rw [← uniform_prefix b a hb h (he h) m hm.le]
    exact measureReal_mono (fun x hx => (show x < leftEnd b h m from hx).le.trans h₁)
  have hj : μ.real (Set.Iic t) ≤ leftEnd b h (m+1) := by
    rw [← uniform_prefix b a hb h (he h) (m+1) hm]
    exact measureReal_mono (fun x hx => (show x ≤ t from hx).trans_lt h₂)
  have hw : leftEnd b h (m+1) = leftEnd b h m + 1/(b:ℝ)^h := by simp [leftEnd,add_div]
  exact hh.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem uniform_law (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b)
    (he : ∀ h m : ℕ, m < b^h → probability b a h m = 1/(b:ℝ)^h) :
    law b a = volume := by
  have h : uniform.map (part b a) = volume.restrict (Set.Ioc (0:ℝ) (0+1)) := by
    apply Measure.ext_of_Iic
    intro t
    have hh : Set.Iic t ∩ Set.Ioc (0:ℝ) (0+1) = Set.Ioc 0 (min t 1) := by
      ext x;simp; tauto
    rw [Measure.restrict_apply measurableSet_Iic,hh,Real.volume_Ioc,sub_zero]
    by_cases ht : t < 0
    · have hz : part b a ⁻¹' Set.Iic t = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
          ht.not_ge (le_trans (Int.fract_nonneg (randomSum b a x)) hx)
      rw [Measure.map_apply (measurable_part _ _) measurableSet_Iic,hz,measure_empty,
        ENNReal.ofReal_of_nonpos ((min_le_left t 1).trans ht.le)]
    by_cases hu : t < 1
    · rw [min_eq_left hu.le]
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans
        (congrArg ENNReal.ofReal (cdf b a hb he t (not_lt.mp ht) hu))
    have hz : part b a ⁻¹' Set.Iic t = Set.univ :=
      Set.eq_univ_of_forall fun x =>
        (Int.fract_lt_one (randomSum b a x)).le.trans (not_lt.mp hu)
    rw [Measure.map_apply (measurable_part _ _) measurableSet_Iic,hz,measure_univ,
      min_eq_right (not_lt.mp hu),ENNReal.ofReal_one]
  have ht := (UnitAddCircle.measurePreserving_mk 0).map_eq
  rw [← h,Measure.map_map (g:=QuotientAddGroup.mk) (AddCircle.continuous_mk' (1:ℝ)).measurable (measurable_part b a)] at ht
  have hf : ((↑) : ℝ → UnitAddCircle) ∘ part b a = point b a :=
    funext fun _ => AddCircle.coe_fract _
  exact (congrArg (fun f => uniform.map f) hf.symm).trans ht

theorem nonnormal (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (hi : Irrational (value b a)) :
    ¬ ∀ h m : ℕ, m < b^h →
      Tendsto (positions b h m (value b a)) atTop (nhds (1/(b:ℝ)^h)) := by
  intro h
  have he := uniform_law b a hb fun j m hm =>
    tendsto_nhds_unique (block_limit _ _ hb ha hi j m hm) (h j m hm)
  have hs := singular b a hb ha
  rw [← he,Measure.MutuallySingular.self_iff] at hs
  exact (NeZero.ne (law b a)) hs

end LambertDigits
