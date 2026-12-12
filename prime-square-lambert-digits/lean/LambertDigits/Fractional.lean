module

public import LambertDigits.Words
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

def part (b : ℕ) (a : ℕ → ℤ) (x : Ω) : ℝ := Int.fract (randomSum b a x)

theorem measurable_sum (b : ℕ) (a : ℕ → ℤ) : Measurable (randomSum b a) :=
  Measurable.tsum (fun d => (term_continuous b a d).measurable)

theorem measurable_part (b : ℕ) (a : ℕ → ℤ) : Measurable (part b a) :=
  (measurable_sum b a).fract

theorem arc_iff (u v y : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1) :
    (y:UnitAddCircle) ∈ arc u v ↔ Int.fract y ∈ Set.Ico u v := by
  constructor
  · rintro ⟨x,hx,he⟩
    have hi : x ∈ Set.Ico 0 (0+(1:ℝ)) := ⟨hu.trans hx.1,by rw [zero_add];exact hx.2.trans_le hv⟩
    have ht : Int.fract y ∈ Set.Ico 0 (0+(1:ℝ)) :=
      ⟨Int.fract_nonneg _,by rw [zero_add];exact Int.fract_lt_one _⟩
    rw [← (AddCircle.coe_eq_coe_iff_of_mem_Ico hi ht).mp (he.trans (AddCircle.coe_fract _).symm)]
    exact hx
  exact fun h => ⟨_,h,AddCircle.coe_fract _⟩

theorem part_probability (b : ℕ) (a : ℕ → ℤ) (h m : ℕ) (hb : 2 ≤ b) (hm : m < b^h) :
    (uniform.map (part b a)).real (Set.Ico (leftEnd b h m) (leftEnd b h (m+1))) =
      probability b a h m := by
  obtain ⟨hu,h,hv⟩ := word_bounds b h m hb hm
  rw [probability,law,Measure.real,Measure.real,
    Measure.map_apply (measurable_part b a) measurableSet_Ico,
    Measure.map_apply (measurable_point b a) (measurable_arc _ _ h)]
  congr 2
  ext x
  exact (arc_iff _ _ _ hu hv).symm

theorem uniform_prefix (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b)
    (h : ℕ) (he : ∀ m < b^h, probability b a h m = 1/(b:ℝ)^h)
    (m : ℕ) (hm : m ≤ b^h) :
    (uniform.map (part b a)).real (Set.Iio (leftEnd b h m)) = leftEnd b h m := by
  induction m with
  | zero =>
    have hz : part b a ⁻¹' Set.Iio 0 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x => not_lt.mpr (Int.fract_nonneg _)
    simp [leftEnd,Measure.real,Measure.map_apply (measurable_part b a) measurableSet_Iio,hz]
  | succ m ih =>
    have hi := (word_bounds b h m hb hm).2.1
    have hd : Disjoint (Set.Iio (leftEnd b h m)) (Set.Ico (leftEnd b h m) (leftEnd b h (m+1))) :=
      Set.disjoint_left.mpr (fun _ hx hy => (not_lt.mpr hy.1) hx)
    rw [← Set.Iio_union_Ico_eq_Iio hi.le,measureReal_union hd measurableSet_Ico,ih (by omega),
      part_probability b a h m hb hm,he m hm]
    simp [leftEnd,add_div]

end LambertDigits
