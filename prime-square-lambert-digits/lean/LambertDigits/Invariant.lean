module

public import LambertDigits.Distribution
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

theorem invariant (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a)) :
    MeasurePreserving (b • ·) (law b a) (law b a) := by
  have h : Continuous (fun x : UnitAddCircle => b • x) := continuous_const_smul b
  refine ⟨h.measurable,?_⟩
  rw [law,Measure.map_map h.measurable (measurable_point _ _)]
  have he : (fun y : UnitAddCircle => b • y) ∘ point b a =ᵐ[uniform]
      point b a ∘ (step + ·) := (point_shift _ _ hb ha).mono (fun _ h => h.symm)
  rw [Measure.map_congr he,← Measure.map_map (measurable_point b a)
    ergodic.toMeasurePreserving.measurable,ergodic.toMeasurePreserving.map_eq]

theorem ergodic_law (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a)) :
    Ergodic (b • ·) (law b a) := by
  apply Ergodic.of_preimage_eq (invariant _ _ hb ha)
  intro s hs he
  have hv : (step + ·) ⁻¹' (point b a ⁻¹' s) =ᵐ[uniform] point b a ⁻¹' s := by
    filter_upwards [point_shift _ _ hb ha] with x hx
    change (point b a (step+x) ∈ s) ↔ (point b a x ∈ s)
    rw [hx]
    exact Iff.of_eq (congrArg (fun u : Set UnitAddCircle => point b a x ∈ u) he)
  have hu := ergodic.toPreErgodic.measure_self_or_compl_eq_zero
    (hs.preimage (measurable_point _ _)).nullMeasurableSet hv
  rw [eventuallyEmptyOrUniv_iff',ae_eq_empty,ae_eq_univ]
  rwa [law,Measure.map_apply (measurable_point _ _) hs,
    Measure.map_apply (measurable_point _ _) hs.compl,Set.preimage_compl]

theorem atom_period (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (x : UnitAddCircle) (hx : law b a {x} ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ y ∈ (law b a).support, b^m • y = y := by
  have h := ergodic_law _ _ hb ha
  obtain ⟨u,hu,m,hm,hx'⟩ := h.toMeasurePreserving.conservative.exists_mem_iterate_mem'
    (measurableSet_singleton x) hx
  have he : ∀ n, (fun y : UnitAddCircle => b • y)^[n] u = b^n • u := by
    intro n
    induction n with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',ih,pow_succ',mul_smul]
  change u=x at hu
  change (fun y : UnitAddCircle => b • y)^[m] u = x at hx'
  rw [he,hu] at hx'
  let S := {y : UnitAddCircle | b^m • y = y}
  have hs : IsClosed S := isClosed_eq (continuous_const_smul _) continuous_id
  have hi : S ⊆ (b • ·) ⁻¹' S := by
    intro y hy
    change b^m • (b • y) = b • y
    rw [smul_comm (b^m) b,show b^m • y = y from hy]
  refine ⟨m,Nat.pos_of_ne_zero hm,?_⟩
  rcases h.ae_empty_or_univ_of_ae_le_preimage hs.measurableSet.nullMeasurableSet
    hi.eventuallySubset with hz|hf
  · exact False.elim (hx (measure_mono_null (Set.singleton_subset_iff.mpr (show x ∈ S from hx'))
      (by rw [measure_congr hz,measure_empty])))
  have ht : S ∈ ae (law b a) := by
    filter_upwards [hf] with y hy
    exact hy.mpr (Set.mem_univ y)
  exact fun y hy => Measure.support_subset_of_isClosed hs ht hy

theorem irrational_support (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (hs : (value b a : UnitAddCircle) ∈ (law b a).support) (hi : Irrational (value b a)) :
    ∀ x : UnitAddCircle, law b a {x} = 0 := by
  intro x
  by_contra h
  obtain ⟨m,hm,he⟩ := atom_period _ _ hb ha _ h
  have ht := sub_eq_zero.mpr (he _ hs)
  rw [← AddCircle.coe_nsmul,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff] at ht
  obtain ⟨z,hz⟩ := ht
  rw [nsmul_eq_mul,Nat.cast_pow,zsmul_eq_mul,mul_one] at hz
  apply hi
  refine ⟨(z:ℚ)/((b:ℚ)^m-1),?_⟩
  push_cast
  apply (div_eq_iff (by linarith [SparseLambert.power _ _ hb hm] : (b:ℝ)^m-1 ≠ 0)).mpr
  linarith

end LambertDigits
