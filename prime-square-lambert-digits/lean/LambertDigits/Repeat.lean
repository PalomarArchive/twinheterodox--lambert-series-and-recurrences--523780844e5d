module

public import LambertDigits.Agreement

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

def missed (b : ℕ) (a : ℕ → ℤ) (J : ℕ) : Set Ω :=
  {x | ¬ Matches b (point b a x) (finiteSum b a J x : UnitAddCircle)}

theorem measurable_missed (b : ℕ) (a : ℕ → ℤ) (J : ℕ) (hb : 2 ≤ b) :
    MeasurableSet (missed b a J) := by
  have hc : Continuous (finiteSum b a J) :=
    continuous_finsetSum _ fun d _ => term_continuous _ _ d
  exact measurable_miss b hb _ _ (measurable_point _ _)
    ((AddCircle.continuous_mk' (1:ℝ)).comp hc).measurable

theorem missed_limit (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (hi : Irrational (value b a)) :
    Tendsto (fun J => uniform.real (missed b a J)) atTop (nhds 0) := by
  classical
  have hm := fun J => measurable_missed b a J hb
  have he : ∀ᵐ x ∂uniform, ∀ m, point b a x ∉ frontier (cell b m) := by
    apply ae_all_iff.mpr
    intro i
    exact (ae_map_iff (measurable_point b a).aemeasurable
      (p:= fun y => y ∉ frontier (cell b i)) isClosed_frontier.measurableSet.compl).mp
      ((off_cells b a hb ha hi).mono fun _ h => h i)
  let f := fun J => (missed b a J).indicator (1 : Ω → ℝ)
  have hh : Tendsto (fun J => ∫ x, f J x ∂uniform) atTop
      (nhds (∫ _ : Ω, (0:ℝ) ∂uniform)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun J => (measurable_const.indicator (hm J)).aestronglyMeasurable) (integrable_const _)
    · intro J
      apply ae_of_all
      intro x
      change ‖(missed b a J).indicator (1 : Ω → ℝ) x‖ ≤ 1
      simp only [Set.indicator,Pi.one_apply]
      split <;> simp
    filter_upwards [random_convergence b a hb ha,he] with x hx hx'
    have hv : Tendsto (fun J => (finiteSum b a J x : UnitAddCircle)) atTop (nhds (point b a x)) :=
      (AddCircle.continuous_mk' (1:ℝ)).continuousAt.tendsto.comp hx.hasSum.tendsto_sum_nat
    apply tendsto_const_nhds.congr'
    filter_upwards [hv.eventually (stable _ _ hx')] with J hj
    exact (Set.indicator_of_notMem (show x ∉ missed b a J from fun h => h hj) _).symm
  simp only [f,integral_indicator_one (hm _),integral_zero] at hh
  exact hh

theorem shift_limit (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (hi : Irrational (value b a)) (K : ℕ → ℕ)
    (hk : ∀ d : ℕ, 0 < d → a d ≠ 0 → ∀ᶠ j in atTop, d ∣ K j) :
    Tendsto (fun j => (law b a).real (disagreement b (K j))) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨J,hJ⟩ := ((missed_limit b a hb ha hi).eventually_lt_const
    (show 0 < ε/2 by positivity)).exists
  have hp : ∀ᶠ j in atTop, ∀ d ∈ range J, 0 < d → a d ≠ 0 → d ∣ K j := by
    apply (eventually_all_finset _).mpr
    intro d _
    by_cases hd : 0 < d ∧ a d ≠ 0
    · exact (hk d hd.1 hd.2).mono fun _ h _ _ => h
    exact Eventually.of_forall fun _ hu hv => (hd ⟨hu,hv⟩).elim
  filter_upwards [hp] with j hj
  let t := fun x => K j • step + x
  have hfix : ∀ x, finiteSum b a J (t x) = finiteSum b a J x := by
    intro x
    apply sum_congr rfl
    intro d hd
    by_cases hz : d=0
    · subst d; rfl
    by_cases h0 : a d = 0
    · simp [randomTerm,h0]
    unfold t
    rw [randomTerm,randomTerm,residue_shift _ _ (by omega),Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (hj d hd (by omega) h0),zero_add,Nat.mod_mod,phase_period]
  let S := missed b a J
  let T := {x | ¬ Matches b (point b a x) (point b a (t x))}
  have ht : T ⊆ S ∪ t ⁻¹' S := by
    intro x hx
    by_contra hn
    have hu : Matches b (point b a x) (finiteSum b a J x) :=
      of_not_not (fun h => hn (.inl h))
    have hv : Matches b (point b a (t x)) (finiteSum b a J (t x)) :=
      of_not_not (fun h => hn (.inr h))
    rw [hfix] at hv
    exact hx fun m => (hu m).trans (hv m).symm
  have he : point b a ⁻¹' disagreement b (K j) =ᵐ[uniform] T := by
    filter_upwards [translated b a hb ha (K j)] with x hx
    change (¬ Matches b (point b a x) (b^K j • point b a x)) ↔ ¬ Matches b (point b a x) (point b a (t x))
    unfold t
    rw [hx]
  have hm : uniform.real (t ⁻¹' S) = uniform.real S :=
    (measurePreserving_add_left uniform (K j • step)).measureReal_preimage
      (measurable_missed _ _ _ hb).nullMeasurableSet
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg,law,Measure.real,
    Measure.map_apply (measurable_point b a) (measurable_disagreement b _ hb)]
  change uniform.real _ < ε
  rw [measureReal_congr he]
  apply ((measureReal_mono ht).trans (measureReal_union_le ..)).trans_lt
  rw [hm]
  exact (add_lt_add hJ hJ).trans_eq (by ring)

end LambertDigits
