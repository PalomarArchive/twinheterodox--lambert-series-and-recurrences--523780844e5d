module
public import FixedShifts.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
noncomputable section
namespace FixedShifts
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Strict acceptance keeps the remainder positive, including at an endpoint. -/
def balance (u : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => if u n < balance u x n then balance u x n - u n else balance u x n

theorem preimage_bound (u : ℕ → ℝ) (n : ℕ) (s : Set ℝ) :
    volume ((fun x => balance u x n) ⁻¹' s) ≤ 2^n * volume s := by
  induction n generalizing s with
  | zero => simp [balance]
  | succ n ih =>
    let f := fun x => balance u x n
    let t := (fun y => y + -u n) ⁻¹' s
    have h : (fun x => balance u x (n+1)) ⁻¹' s ⊆ (f ⁻¹' s) ∪ (f ⁻¹' t) := by
      intro x hx
      change balance u x (n+1) ∈ s at hx
      rw [balance] at hx
      split at hx
      · right
        exact (show f x + -u n ∈ s from by simpa [sub_eq_add_neg, f] using hx)
      · exact Or.inl hx
    refine (measure_mono h).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add (ih s) (ih t)).trans ?_
    unfold t
    rw [measure_preimage_add_right, pow_succ, mul_right_comm, mul_two]

theorem approximation (E : ℕ → Bool) (j : ℕ) :
    1 / 2^(j+1) ≤ weight E j ∧
    weight E j - 1 / 2^(j+1) ≤ 1 / (2^j)^2 := by
  have h := large j
  constructor
  · exact (one_div_le_one_div_of_le (by linarith) (by linarith)).trans (lower E j)
  let c : ℝ := if 2 ≤ j ∧ E j then 2 else 1
  have hc : c ≤ 2 := by unfold c; split <;> norm_num
  have hc' : c ≤ 2^j := by
    by_cases hj : j = 0
    · simp [hj, c]
    · exact hc.trans (by simpa only [show j - 1 + 1 = j by omega] using large (j-1))
  change 1 / ((2:ℝ)^(j+1) - c) - _ ≤ _
  rw [pow_succ] at h ⊢
  have hp : 0 < (2:ℝ)^j * 2 - c := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (2:ℝ)^j)]

def scaled (E : ℕ → Bool) (k m j : ℕ) : ℝ := 2^(m+k) * weight E (j+m)

def exceptional (E : ℕ → Bool) (k m : ℕ) : Set ℝ :=
  ⋃ j : ℕ, (fun x => balance (scaled E k m) x j) ⁻¹'
    Ioc (2^k / 2^(j+1)) (scaled E k m j)

theorem level_bound (E : ℕ → Bool) (k m j : ℕ) :
    (2:ℝ)^j * (scaled E k m j - 2^k / 2^(j+1)) ≤
      2^k * (1/2)^m * (1/2)^j := by
  have h := mul_le_mul_of_nonneg_left (approximation E (j+m)).2
    (by positivity : (0:ℝ) ≤ 2^j * 2^(m+k))
  unfold scaled
  simp only [pow_add, pow_one, div_pow, one_pow] at h ⊢
  field_simp at h ⊢
  linarith

theorem exception_bound (E : ℕ → Bool) (k m : ℕ) :
    volume (exceptional E k m) ≤ ENNReal.ofReal (2^k * (1/2)^m * 2) := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left ((2:ℝ)^k * (1/2)^m)
  refine (measure_iUnion_le _).trans (le_trans (b := ∑' j : ℕ,
    ENNReal.ofReal ((2:ℝ)^k * (1/2)^m * (1/2)^j)) ?_ ?_)
  · apply tsum_le_tsum
    intro j
    refine (preimage_bound _ _ _).trans ?_
    rw [Real.volume_Ioc, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (level_bound E k m j)
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h,
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

end FixedShifts
