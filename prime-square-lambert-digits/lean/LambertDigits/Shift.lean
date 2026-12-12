module

public import LambertDigits.Phases
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

def point (b : ℕ) (a : ℕ → ℤ) (x : Ω) : UnitAddCircle := ↑(randomSum b a x)

def law (b : ℕ) (a : ℕ → ℤ) : Measure UnitAddCircle := uniform.map (point b a)

def orbit (b : ℕ) (a : ℕ → ℤ) (n : ℕ) : UnitAddCircle := b^n • (value b a : UnitAddCircle)

def advance (b K : ℕ) (u : UnitAddCircle) := b^K • u

def finiteSum (b : ℕ) (a : ℕ → ℤ) (N : ℕ) (x : Ω) : ℝ :=
  ∑ d ∈ range N, randomTerm b a d x

theorem measurable_point (b : ℕ) (a : ℕ → ℤ) : Measurable (point b a) :=
  (AddCircle.continuous_mk' (1:ℝ)).measurable.comp
    (Measurable.tsum (fun d => (term_continuous b a d).measurable))

instance (b : ℕ) (a : ℕ → ℤ) : IsProbabilityMeasure (law b a) :=
  ⟨by rw [law,Measure.map_apply (measurable_point b a) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

theorem distance (s t : ℝ) : dist (s : UnitAddCircle) (t : UnitAddCircle) ≤ |s-t| := by
  rw [dist_eq_norm,← AddCircle.coe_sub,UnitAddCircle.norm_eq]
  simpa using round_le (s-t) 0

theorem phase_period (b d n : ℕ) : phase b d (n%d) = phase b d n := by simp [phase]

theorem one_term (b d n : ℕ) (z : ℤ) (hb : 2 ≤ b) :
    ((z * phase b d (n+1) : ℝ) : UnitAddCircle) =
      b • ((z * phase b d n : ℝ) : UnitAddCircle) := by
  symm
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,← sub_eq_zero,← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff]
  rw [mul_left_comm,← mul_sub]
  change ∃ j : ℤ, j • (1:ℝ) = (z:ℝ)*((b:ℝ)*SparseLambert.kernel b d n -
    SparseLambert.kernel b d (n+1))
  rw [SparseLambert.step b d n hb]
  split
  · exact ⟨z,by simp⟩
  exact ⟨0,by simp⟩

theorem finiteSum_shift (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (N : ℕ) (x : Ω) :
    (finiteSum b a N (step+x) : UnitAddCircle) = b • (finiteSum b a N x : UnitAddCircle) := by
  induction N with
  | zero => simp [finiteSum]
  | succ d ih =>
    have h : (randomTerm b a d (step+x) : UnitAddCircle) =
        b • (randomTerm b a d x : UnitAddCircle) := by
      by_cases hd : d=0
      · simp [hd,randomTerm,phase]
      have he := residue_shift d 1 (by omega) x
      rw [one_smul,add_comm 1] at he
      rw [randomTerm,randomTerm,he,phase_period,one_term b _ _ _ hb]
    unfold finiteSum at *
    rw [sum_range_succ,sum_range_succ,AddCircle.coe_add,AddCircle.coe_add,ih,h,smul_add]

theorem point_shift (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a)) :
    ∀ᵐ x ∂uniform, point b a (step+x) = b • point b a x := by
  have ht := random_convergence b a hb ha
  filter_upwards [ht,(measurePreserving_add_left uniform step).quasiMeasurePreserving.ae ht]
    with x hx hx'
  have h : ∀ y, Summable (fun d => randomTerm b a d y) →
      Tendsto (fun N => (finiteSum b a N y : UnitAddCircle)) atTop (nhds (point b a y)) :=
    fun _ hy => (AddCircle.continuous_mk' (1:ℝ)).continuousAt.tendsto.comp
      hy.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique (h _ hx')
    (((h _ hx).const_smul b).congr' (Eventually.of_forall fun N => (finiteSum_shift b a hb N x).symm))

theorem orbit_series (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (weight a)) (n : ℕ) :
    orbit b a n = (SparseLambert.series b a n : UnitAddCircle) := by
  induction n with
  | zero =>
    rw [orbit,pow_zero,one_smul];exact congrArg (fun y : ℝ => (y:UnitAddCircle))
      (SparseLambert.at_zero b a)
  | succ n ih =>
    rw [orbit,pow_succ',mul_smul,← orbit,ih,← AddCircle.coe_nsmul,nsmul_eq_mul,← sub_eq_zero,
      ← AddCircle.coe_sub,SparseLambert.translate b a hb ha,AddCircle.coe_eq_zero_iff]
    exact ⟨_,by rw [zsmul_eq_mul,mul_one]⟩

end LambertDigits
