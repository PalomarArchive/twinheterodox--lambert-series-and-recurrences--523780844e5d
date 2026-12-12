module

public import LambertDigits.SmallTail

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

theorem prescribed_support (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (v : ℕ → ℝ) (y : ℝ) (hv : Tendsto v atTop (nhds y))
    (h : ∀ᶠ J in atTop, ∃ M u : ℕ, u < M ∧ (∀ d ≥ J, d.gcd M ∣ u ∨ a d = 0) ∧
      ∀ x, residue M x = u → finiteSum b a J x = v J) :
    (y : UnitAddCircle) ∈ (law b a).support := by
  rw [← (Measure.isClosed_support (μ:=law b a)).closure_eq,Metric.mem_closure_iff]
  intro ε hε
  have he : 0 < ε/2 := by positivity
  have ht := (tendsto_sum_nat_add (weight a)).const_mul 2
  rw [mul_zero] at ht
  obtain ⟨J,hJ,ht',hv',M,u,hu,hg,heq⟩ := ((eventually_gt_atTop 0).and
    ((ht.eventually_lt_const he).and ((Metric.tendsto_nhds.mp hv _ he).and h))).exists
  obtain ⟨x,hx,hp,hh⟩ := select_tail _ _ hb ha M u J hu hJ hg _ ht'
  rw [heq x hx,← Real.dist_eq] at hh
  refine ⟨point b a x,hp,(distance _ _).trans_lt ?_⟩
  rw [← Real.dist_eq,dist_comm]
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hh hv').trans_eq (by ring))

theorem start_support (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a)) :
    (value b a : UnitAddCircle) ∈ (law b a).support := by
  have h := SparseLambert.convergence b a hb ha 0
  rw [show value b a = SparseLambert.series b a 0 from SparseLambert.at_zero b a]
  apply prescribed_support b a hb ha _ _ h.hasSum.tendsto_sum_nat
  apply Eventually.of_forall
  intro J
  refine ⟨J.factorial,0,Nat.factorial_pos _,fun _ _ => .inl (dvd_zero _),?_⟩
  intro x hx
  apply sum_congr rfl;intro d hd
  by_cases h : d=0
  · simp [randomTerm,phase,SparseLambert.term,SparseLambert.kernel,h]
  have he := compatible_mod _ _ (by omega : 0 < d) (Nat.factorial_pos J)
    (Nat.dvd_factorial (by omega) (mem_range.mp hd).le) x
  rw [hx,Nat.zero_mod] at he
  rw [randomTerm,← he];rfl

theorem support_orbit (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a)) :
    (law b a).support = closure (Set.range (orbit b a)) := by
  apply le_antisymm
  · apply Measure.support_subset_of_isClosed isClosed_closure
    rw [mem_ae_iff]
    have ht := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (distribution b a hb ha)
      (isClosed_closure (s:=Set.range (orbit b a))).isOpen_compl
    have hz : ∀ N, (empirical b a N : Measure UnitAddCircle) (closure (Set.range (orbit b a)))ᶜ = 0 := by
      intro N
      change (uniform.map (samplePoint b a N)) _ = _
      rw [Measure.map_apply (sample_measurable _ _ _) isClosed_closure.measurableSet.compl]
      have he : samplePoint b a N ⁻¹' (closure (Set.range (orbit b a)))ᶜ = ∅ := by
        apply Set.eq_empty_of_forall_notMem;intro x hx
        exact hx (subset_closure (Set.mem_range_self (residue (N+1) x)))
      rw [he,measure_empty]
    simp_rw [hz,liminf_const] at ht
    exact le_bot_iff.mp ht
  apply closure_minimal _ Measure.isClosed_support
  rintro _ ⟨n,rfl⟩
  induction n with
  | zero => simpa [orbit] using start_support b a hb ha
  | succ n ih =>
    rw [orbit,pow_succ',mul_smul,← orbit]
    let f := fun x : UnitAddCircle => b • x
    have hc : Continuous f := continuous_const_smul b
    have hi := invariant _ _ hb ha
    have ht : f ⁻¹' (law b a).support ∈ ae (law b a) := by
      rw [mem_ae_iff,← Set.preimage_compl,hi.measure_preimage
        Measure.isClosed_support.measurableSet.compl.nullMeasurableSet]
      exact Measure.measure_compl_support
    exact Measure.support_subset_of_isClosed (Measure.isClosed_support.preimage hc) ht ih

theorem atomless (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (hi : Irrational (value b a)) : ∀ x : UnitAddCircle, law b a {x} = 0 :=
  irrational_support b a hb ha (start_support _ _ hb ha) hi

end LambertDigits
