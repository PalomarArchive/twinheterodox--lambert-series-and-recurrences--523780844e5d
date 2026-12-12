module

public import LambertDigits.Truncation

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

def samplePoint (b : ℕ) (a : ℕ → ℤ) (N : ℕ) (x : Ω) :=
  orbit b a (residue (N+1) x)

theorem sample_measurable (b : ℕ) (a : ℕ → ℤ) (N : ℕ) : Measurable (samplePoint b a N) :=
  ((continuous_of_discreteTopology (f := orbit b a)).comp (continuous_residue (N+1))).measurable

def empirical (b : ℕ) (a : ℕ → ℤ) (N : ℕ) : ProbabilityMeasure UnitAddCircle :=
  ⟨uniform.map (samplePoint b a N), ⟨by
    rw [Measure.map_apply (sample_measurable b a N) MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩⟩

theorem integral_limit (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (f : UnitAddCircle → ℝ) (hf : Continuous f) (C : ℝ) (hc : ∀ x y, dist (f x) (f y) ≤ C) :
    Tendsto (fun J => ∫ x, f (finiteSum b a J x : UnitAddCircle) ∂uniform) atTop
      (nhds (∫ x, f (point b a x) ∂uniform)) := by
  have hco := AddCircle.continuous_mk' (1:ℝ)
  apply tendsto_integral_of_dominated_convergence (fun _ => C+‖f 0‖)
  · intro J
    have ht : Continuous (finiteSum b a J) :=
      continuous_finsetSum _ fun d _ => term_continuous b a d
    exact (hf.comp (hco.comp ht)).aestronglyMeasurable
  · exact integrable_const _
  · intro J
    apply ae_of_all;intro x
    exact (norm_le_norm_sub_add _ (f 0)).trans
      (add_le_add_left (by rw [← dist_eq_norm];exact hc _ _) _)
  filter_upwards [random_convergence b a hb ha] with x hx
  exact (hf.comp hco).continuousAt.tendsto.comp hx.hasSum.tendsto_sum_nat

theorem test_limit (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (f : UnitAddCircle → ℝ) (hf : Continuous f) (C : ℝ) (hc : ∀ x y, dist (f x) (f y) ≤ C)
    (L : ℝ) (hL : 0 ≤ L) (hl : ∀ x y, dist (f x) (f y) ≤ L * dist x y) :
    Tendsto (fun N => average N (fun n => f (orbit b a n))) atTop
      (nhds (∫ x, f (point b a x) ∂uniform)) := by
  have ht := (tendsto_sum_nat_add (weight a)).const_mul (2*L)
  rw [mul_zero] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨J,hJ,hJ'⟩ := ((ht.eventually_lt_const he).and
    (Metric.tendsto_nhds.mp (integral_limit _ _ hb ha f hf C hc) _ he)).exists
  have hj := finite_law b a J (fun r => f (r:UnitAddCircle))
  filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp hj _ he] with N hn h
  have h₁ := (test_error b a hb ha N J hn f L hL hl).trans_lt hJ
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₁
    ((dist_triangle _ _ _).trans_lt (add_lt_add h hJ'))).trans_eq (by ring))

theorem distribution (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a)) :
    Tendsto (empirical b a) atTop (nhds (⟨law b a,inferInstance⟩ : ProbabilityMeasure UnitAddCircle)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C,hC⟩ ⟨L,hL⟩
  have ht := test_limit b a hb ha f hL.continuous C hC L (by positivity) hL.dist_le_mul
  change Tendsto (fun N => ∫ y, f y ∂uniform.map (samplePoint b a N)) atTop
    (nhds (∫ y, f y ∂uniform.map (point b a)))
  rw [integral_map (measurable_point _ _).aemeasurable hL.continuous.aestronglyMeasurable]
  apply (ht.comp (tendsto_add_atTop_nat 1)).congr'
  apply Eventually.of_forall
  intro N
  simp only [Function.comp_apply]
  rw [integral_map (sample_measurable _ _ _).aemeasurable hL.continuous.aestronglyMeasurable]
  exact (integrate_residue (N+1) (by omega) (fun n => f (orbit b a n))).symm

end LambertDigits
