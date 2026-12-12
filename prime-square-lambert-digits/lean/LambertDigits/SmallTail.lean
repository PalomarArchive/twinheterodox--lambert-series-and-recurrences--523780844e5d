module

public import LambertDigits.Gate

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

theorem select_tail (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a))
    (M u J : ℕ) (hu : u < M) (hJ : 0 < J)
    (hg : ∀ d ≥ J, d.gcd M ∣ u ∨ a d = 0)
    (δ : ℝ) (hδ : 2*(∑' d, weight a (d+J)) < δ) :
    ∃ x, residue M x = u ∧ point b a x ∈ (law b a).support ∧
      |randomSum b a x - finiteSum b a J x| < δ := by
  let F := fun i x => gate M u x * |randomTerm b a (i+J) x|
  have hnn : ∀ i x, 0 ≤ F i x := fun i x => mul_nonneg (gate_nonneg ..) (abs_nonneg _)
  have hc : ∀ i, Continuous (F i) := fun i =>
    (gate_continuous M u).mul (term_continuous b a (i+J)).abs
  have hs : Summable (fun i => 2 * weight a (i+J)) := ((summable_nat_add_iff J).mpr ha).mul_left _
  have hp : ∀ᵐ x ∂uniform, point b a x ∈ (law b a).support :=
    (ae_map_iff (measurable_point b a).aemeasurable
      (Measure.isClosed_support (μ := law b a)).measurableSet).mp Measure.support_mem_ae
  have hw : ∀ d, 0 ≤ weight a d := fun d => by unfold weight;positivity
  have hpos := lt_of_le_of_lt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (tsum_nonneg fun d => hw (d+J))) hδ
  by_contra hn
  have hle : ∀ᵐ x ∂uniform, ENNReal.ofReal (gate M u x * δ) ≤
      ∑' i, ENNReal.ofReal (F i x) := by
    filter_upwards [hp,random_convergence b a hb ha] with x hx h
    by_cases he : residue M x = u
    · have hv : δ ≤ |randomSum b a x - finiteSum b a J x| :=
        le_of_not_gt fun ht => hn ⟨x,he,hx,ht⟩
      rw [randomSum,← h.sum_add_tsum_nat_add J,finiteSum,add_sub_cancel_left] at hv
      have ht := ((summable_nat_add_iff J).mpr h).abs
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => hnn i x) (ht.mul_left _)]
      apply ENNReal.ofReal_le_ofReal
      unfold F;rw [tsum_mul_left]
      apply mul_le_mul_of_nonneg_left _ (gate_nonneg ..)
      apply hv.trans
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f:=fun i => randomTerm b a (i+J) x) (by simp only [Real.norm_eq_abs];exact ht)
    simp [gate,he]
  have hgint : Integrable (gate M u) uniform :=
    integrableOn_univ.mp ((gate_continuous M u).continuousOn.integrableOn_compact isCompact_univ)
  have h₁ := lintegral_mono_ae hle
  rw [← ofReal_integral_eq_lintegral_ofReal (hgint.mul_const δ)
    (ae_of_all _ fun x => mul_nonneg (gate_nonneg M u x) hpos.le),
    integral_mul_const,gate_mean M u hu,one_mul,
    lintegral_tsum (fun i => (hc i).measurable.ennreal_ofReal.aemeasurable)] at h₁
  have h₂ : ENNReal.ofReal δ ≤ ∑' i, ENNReal.ofReal (2 * weight a (i+J)) := by
    apply h₁.trans
    apply tsum_le_tsum
    intro i
    dsimp only
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_univ.mp ((hc i).continuousOn.integrableOn_compact isCompact_univ))
      (ae_of_all _ (hnn i))]
    exact ENNReal.ofReal_le_ofReal (conditional_mean _ _ hb M _ _ hu (by omega)
      (hg (i+J) (by omega)))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (by norm_num) (hw (i+J))) hs,
    tsum_mul_left] at h₂
  exact (not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (tsum_nonneg fun i => hw (i+J)))).mp h₂)) hδ

end LambertDigits
