module

public import LambertDigits.Shift

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

def average (N : ℕ) (g : ℕ → ℝ) : ℝ := (∑ n ∈ range N, g n) / N

theorem repeat_sum (g : ℕ → ℝ) (M : ℕ) (h : ∀ i, g (M+i) = g i) (q n : ℕ) :
    ∑ i ∈ range (M*q+n), g i = q * (∑ i ∈ range M, g i) + ∑ i ∈ range n, g i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,add_comm (M*q),add_assoc,sum_range_add]
    simp_rw [h]
    rw [ih,Nat.cast_succ]
    ring

theorem periodic_average (g : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (h : ∀ i, g (M+i) = g i) :
    Tendsto (fun N => average N g) atTop (nhds (average M g)) := by
  let v := average M g
  let C := ∑ i ∈ range M, |g i-v|
  have hz : Tendsto (fun N : ℕ => C / (N:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,hz.eventually_lt_const hε] with N hN hn
  have hv : ∑ i ∈ range M, g i = M*v := by
    unfold v average;field_simp
  have he : (∑ i ∈ range N, g i) - N*v = ∑ i ∈ range (N%M), (g i-v) := by
    have ht := repeat_sum g M h (N/M) (N%M)
    rw [Nat.div_add_mod,hv] at ht
    rw [ht,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    have hh : (M:ℝ) * ((N/M:ℕ):ℝ) + ((N%M:ℕ):ℝ) = N := by exact_mod_cast Nat.div_add_mod N M
    linarith [congrArg (fun x : ℝ => x*v) hh]
  have hd : average N g - v = (∑ i ∈ range (N%M), (g i-v)) / N := by
    rw [← he,sub_div,mul_div_cancel_left₀ _ (by positivity : (N:ℝ) ≠ 0)]
    rfl
  change dist (average N g) v < ε
  rw [Real.dist_eq,hd,abs_div,abs_of_pos (by positivity : (0:ℝ)<N)]
  apply lt_of_le_of_lt _ hn
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mod_lt N hM).le) (fun _ _ _ => abs_nonneg _)))
    (by positivity)

def finitePhase (b : ℕ) (a : ℕ → ℤ) (J n : ℕ) : ℝ :=
  ∑ d ∈ range J, (a d:ℝ) * phase b d n

theorem finite_law (b : ℕ) (a : ℕ → ℤ) (J : ℕ) (f : ℝ → ℝ) :
    Tendsto (fun N => average N (fun n => f (finitePhase b a J n))) atTop
      (nhds (∫ x, f (finiteSum b a J x) ∂uniform)) := by
  let M := J.factorial
  have hM := Nat.factorial_pos J
  have he : ∀ x, finiteSum b a J x = finitePhase b a J (residue M x) := by
    intro x;apply sum_congr rfl
    intro d hd
    by_cases h : d=0
    · simp [h,randomTerm,phase]
    have hv := compatible_mod d M (by omega) hM
      (Nat.dvd_factorial (by omega) (mem_range.mp hd).le) x
    rw [randomTerm,← hv,phase_period]
  simp_rw [he]
  rw [integrate_residue M hM (fun n => f (finitePhase b a J n))]
  apply periodic_average _ M hM
  intro n
  congr 1;apply sum_congr rfl
  intro d hd
  by_cases h : d=0
  · simp [h,phase]
  have hv : d ∣ M := Nat.dvd_factorial (by omega) (mem_range.mp hd).le
  rw [phase,phase,Nat.add_mod,Nat.mod_eq_zero_of_dvd hv,zero_add,Nat.mod_mod]

end LambertDigits
