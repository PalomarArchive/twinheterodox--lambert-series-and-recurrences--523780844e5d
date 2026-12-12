module

public import LambertDigits.Shift

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

theorem translated (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (k : ℕ) : ∀ᵐ x ∂uniform, point b a (k • step+x) = b^k • point b a x := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih,(measurePreserving_add_left uniform (k • step)).quasiMeasurePreserving.ae
      (point_shift b a hb ha)] with x hx hx'
    rw [succ_nsmul,add_comm _ step,add_assoc,hx',hx,pow_succ',mul_smul]

theorem fixed_truncation (b : ℕ) (a : ℕ → ℤ) (J : ℕ) (x : Ω) :
    finiteSum b a J (J.factorial • step+x) = finiteSum b a J x := by
  apply sum_congr rfl
  intro d hd
  by_cases hz : d=0
  · subst d; rfl
  have hh := Nat.dvd_factorial (show 0 < d by omega) (mem_range.mp hd).le
  rw [randomTerm,randomTerm,residue_shift d _ (by omega),Nat.add_mod,
    Nat.mod_eq_zero_of_dvd hh,zero_add,Nat.mod_mod,phase_period]

theorem half_bound (u v : UnitAddCircle) : dist u v ≤ 1/2 := by
  rw [dist_eq_norm]
  simpa using (AddCircle.norm_le_half_period (x:=u-v) (1:ℝ) one_ne_zero)

theorem mean_rigidity (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a)) :
    Tendsto (fun J : ℕ => ∫ u : UnitAddCircle, ‖(b^J.factorial-1) • u‖ ∂law b a)
      atTop (nhds 0) := by
  let g := fun J x => dist (point b a x) (finiteSum b a J x : UnitAddCircle)
  have hm : ∀ J, Measurable (g J) := by
    intro J
    have ht : Continuous (finiteSum b a J) :=
      continuous_finsetSum _ fun d _ => term_continuous b a d
    exact (measurable_point _ _).dist ((AddCircle.continuous_mk' (1:ℝ)).comp ht).measurable
  have he : ∀ J x, ‖g J x‖ ≤ 1/2 := fun J x => by
    rw [Real.norm_of_nonneg (show 0 ≤ g J x from dist_nonneg)]
    exact half_bound _ _
  have ht : Tendsto (fun J => ∫ x, g J x ∂uniform) atTop (nhds (∫ _ : Ω, (0:ℝ) ∂uniform)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1/2)
      (fun J => (hm J).aestronglyMeasurable) (integrable_const _) (fun J => ae_of_all _ (he J))
    filter_upwards [random_convergence b a hb ha] with x hx
    have hv : Tendsto (fun J => (finiteSum b a J x : UnitAddCircle)) atTop (nhds (point b a x)) :=
      (AddCircle.continuous_mk' (1:ℝ)).continuousAt.tendsto.comp hx.hasSum.tendsto_sum_nat
    simpa using (tendsto_const_nhds (x:=point b a x)).dist hv
  rw [integral_zero] at ht
  have htt := ht.add ht
  rw [add_zero] at htt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htt
    (fun J => integral_nonneg fun _ => norm_nonneg _) ?_
  intro J
  let k := J.factorial
  let t := fun x => k • step + x
  have hfi : Integrable (g J) uniform :=
    Integrable.of_bound (hm J).aestronglyMeasurable _ (ae_of_all _ (he J))
  have hgi : Integrable (fun x => g J (t x)) uniform :=
    Integrable.of_bound ((hm J).comp (measurable_const.add measurable_id)).aestronglyMeasurable
      _ (ae_of_all _ fun x => he J (t x))
  have hc : Continuous (fun u : UnitAddCircle => ‖(b^k-1) • u‖) :=
    (continuous_const_smul _).norm
  change (∫ u : UnitAddCircle, ‖(b^k-1) • u‖ ∂uniform.map (point b a)) ≤
    (∫ x, g J x ∂uniform) + ∫ x, g J x ∂uniform
  rw [integral_map (measurable_point _ _).aemeasurable hc.aestronglyMeasurable]
  have hh : (∫ x, g J (t x) + g J x ∂uniform) = (∫ x, g J x ∂uniform) + ∫ x, g J x ∂uniform := by
    rw [integral_add hgi hfi,integral_add_left_eq_self (g J) (k • step)]
  rw [← hh]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hgi.add hfi)
  filter_upwards [translated b a hb ha k] with x hx
  change ‖(b^k-1) • point b a x‖ ≤ g J (t x) + g J x
  have hp : 1 ≤ b^k := Nat.one_le_pow _ _ (by omega)
  have hsub : (b^k-1) • point b a x = b^k • point b a x - point b a x := by
    rw [eq_sub_iff_add_eq,← succ_nsmul, Nat.sub_add_cancel hp]
  rw [hsub,← hx,← dist_eq_norm]
  unfold g t k
  rw [fixed_truncation,dist_comm (point b a x)]
  exact dist_triangle _ _ _

end LambertDigits
