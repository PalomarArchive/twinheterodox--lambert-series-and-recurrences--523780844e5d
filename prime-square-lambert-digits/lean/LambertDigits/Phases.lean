module

public import LambertDigits.Uniform

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

def weight (a : ℕ → ℤ) (d : ℕ) : ℝ := |(a d:ℝ)| / d

def phase (b d n : ℕ) : ℝ := (b:ℝ)^(n%d) / ((b:ℝ)^d-1)

def randomTerm (b : ℕ) (a : ℕ → ℤ) (d : ℕ) (x : Ω) : ℝ :=
  (a d:ℝ) * phase b d (residue d x)

def randomSum (b : ℕ) (a : ℕ → ℤ) (x : Ω) : ℝ :=
  ∑' d, randomTerm b a d x

def value (b : ℕ) (a : ℕ → ℤ) : ℝ := ∑' d, (a d:ℝ) / ((b:ℝ)^d-1)

theorem period_sum (b d : ℕ) (hb : 2 ≤ b) (hd : 0 < d) :
    ∑ i ∈ range d, phase b d i = 1/((b:ℝ)-1) := by
  have hv := SparseLambert.power b d hb hd
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have he : ∀ i ∈ range d, phase b d i = (b:ℝ)^i / ((b:ℝ)^d-1) :=
    fun i hi => by rw [phase,Nat.mod_eq_of_lt (mem_range.mp hi)]
  rw [sum_congr rfl he]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_eq_div_iff (by linarith : (b:ℝ)^d-1 ≠ 0)
    (by linarith : (b:ℝ)-1 ≠ 0),geom_sum_mul,one_mul]

theorem term_continuous (b : ℕ) (a : ℕ → ℤ) (d : ℕ) :
    Continuous (randomTerm b a d) := by
  exact continuous_const.mul ((continuous_of_discreteTopology (f := phase b d)).comp
    (continuous_residue d))

theorem term_mean (b : ℕ) (a : ℕ → ℤ) (d : ℕ) (hb : 2 ≤ b) :
    ∫ x, ‖randomTerm b a d x‖ ∂uniform = weight a d / ((b:ℝ)-1) := by
  by_cases hd : d=0
  · simp [randomTerm,phase,hd,weight]
  have he : ∀ x, ‖randomTerm b a d x‖ = |(a d:ℝ)| * phase b d (residue d x) := by
    intro x
    rw [Real.norm_eq_abs,randomTerm,abs_mul,abs_of_nonneg (show 0 ≤ phase b d (residue d x) from
      SparseLambert.nonnegative b d _ hb)]
  simp_rw [he]
  rw [integral_const_mul,integrate_residue d (by omega) (phase b d),period_sum b d hb (by omega),
    weight]
  ring

theorem random_convergence (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b)
    (ha : Summable (weight a)) : ∀ᵐ x ∂uniform, Summable (fun d => randomTerm b a d x) := by
  let F := fun d x => ‖randomTerm b a d x‖ₑ
  have hf : ∀ d, Measurable (F d) := fun d => (term_continuous b a d).measurable.eNorm
  have hi : ∀ d, ∫⁻ x, F d x ∂uniform = ENNReal.ofReal (weight a d / ((b:ℝ)-1)) := by
    intro d
    have h : Integrable (randomTerm b a d) uniform := integrableOn_univ.mp
      ((term_continuous b a d).continuousOn.integrableOn_compact isCompact_univ)
    rw [← term_mean b a d hb,ofReal_integral_eq_lintegral_ofReal h.norm
      (ae_of_all _ (fun x => norm_nonneg _))]
    simp only [F,ofReal_norm]
  have ht : (∫⁻ x, ∑' d, F d x ∂uniform) ≠ ⊤ := by
    rw [lintegral_tsum (fun d => (hf d).aemeasurable)]
    simp_rw [hi]
    have hv : (2:ℝ) ≤ b := by exact_mod_cast hb
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun d =>
      div_nonneg (show 0 ≤ weight a d by unfold weight;positivity) (by linarith)) (ha.div_const _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hf) ht] with x hx
  have hh : Summable (fun d => ‖randomTerm b a d x‖₊) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp hx.ne
  exact Summable.of_norm (NNReal.summable_coe.mpr hh)

end LambertDigits
