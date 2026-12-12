module

public import LambertDigits.Support

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

open scoped Classical

def frequency (b : ℕ) (a : ℕ → ℤ) (S : Set UnitAddCircle) (N : ℕ) : ℝ :=
  ((range N).filter fun i => orbit b a i ∈ S).card / (N:ℝ)

theorem frequency_limit (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (S : Set UnitAddCircle) (hs : MeasurableSet S) (hn : law b a (frontier S) = 0) :
    Tendsto (frequency b a S) atTop (nhds ((law b a).real S)) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (distribution _ _ hb ha) (E:=S) hn
  have ht := (ENNReal.tendsto_toReal (measure_ne_top (law b a) S)).comp h
  rw [← tendsto_add_atTop_iff_nat 1]
  apply ht.congr'
  apply Eventually.of_forall;intro n
  change (uniform.map (samplePoint b a n)).real S = frequency b a S (n+1)
  have hm : Measurable (S.indicator (1 : UnitAddCircle → ℝ)) := measurable_const.indicator hs
  rw [← integral_indicator_one hs,integral_map (sample_measurable _ _ _).aemeasurable
    hm.aestronglyMeasurable]
  rw [show (∫ x, S.indicator (1 : UnitAddCircle → ℝ) (samplePoint b a n x) ∂uniform) = _
    from integrate_residue (n+1) (by omega) (fun i => S.indicator (1 : UnitAddCircle → ℝ) (orbit b a i))]
  simp [frequency,Set.indicator]

def arc (u v : ℝ) : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ico u v

theorem arc_open (u v : ℝ) : IsOpen (((↑) : ℝ → UnitAddCircle) '' Set.Ioo u v) := by
  have h : IsOpenMap ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.isOpenMap_coe
  exact h _ isOpen_Ioo

theorem measurable_arc (u v : ℝ) (h : u < v) : MeasurableSet (arc u v) := by
  have he : arc u v = insert (u:UnitAddCircle) (((↑):ℝ → UnitAddCircle) '' Set.Ioo u v) := by
    rw [arc,← Set.image_insert_eq]
    congr 1
    ext x
    simp only [Set.mem_Ico,Set.mem_insert_iff,Set.mem_Ioo]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact h₁.eq_or_lt.imp Eq.symm (fun e => ⟨e,h₂⟩)
    rintro (rfl|⟨ha,hb⟩)
    · exact ⟨le_rfl,h⟩
    exact ⟨ha.le,hb⟩
  rw [he]
  exact (arc_open u v).measurableSet.insert _

theorem arc_boundary (u v : ℝ) :
    frontier (arc u v) ⊆ {(u:UnitAddCircle)} ∪ {(v:UnitAddCircle)} := by
  have hs : closure (arc u v) ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Icc u v :=
    closure_minimal (Set.image_mono Set.Ico_subset_Icc_self)
      (isCompact_Icc.image (AddCircle.continuous_mk' (1:ℝ))).isClosed
  rintro x ⟨hx,hn⟩
  obtain ⟨y,⟨hy,hy'⟩,rfl⟩ := hs hx
  rcases hy.eq_or_lt with h|h
  · exact .inl (congrArg _ h.symm)
  rcases hy'.eq_or_lt with e|e
  · exact .inr (congrArg _ e)
  exact (hn (interior_maximal (Set.image_mono Set.Ioo_subset_Ico_self) (arc_open u v)
    ⟨y,⟨h,e⟩,rfl⟩)).elim

theorem frequency_arc (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (hi : Irrational (value b a)) (u v : ℝ) (h : u < v) :
    Tendsto (frequency b a (arc u v)) atTop (nhds ((law b a).real (arc u v))) := by
  have hz := atomless b a hb ha hi
  exact frequency_limit b a hb ha _ (measurable_arc _ _ h)
    (measure_mono_null (arc_boundary u v) (measure_union_null (hz _) (hz _)))

end LambertDigits
