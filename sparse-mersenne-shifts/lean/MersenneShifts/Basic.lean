module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts

/-- Zero marks an omitted exponent. A positive digit is the shift in the denominator. -/
def value (n : ℕ) (b : ℝ) : ℝ := if b = 0 then 0 else 1 / (2 ^ n - b)

def ordinary (n : ℕ) : ℝ := 1 / (2 ^ n - 1)

def tail (n : ℕ) : ℝ := ∑' i : ℕ, ordinary (i + (n+1))

/-- Index zero can only be omitted since any nonzero shift must lie in [1,2^n). -/
def Expansion (x : ℝ) (u : ℕ → ℝ) : Prop :=
  (∀ n, u n = 0 ∨ (1 ≤ u n ∧ u n < 2 ^ n)) ∧
  (∀ N : ℕ, ∃ n ≥ N, u n ≠ 0) ∧
  HasSum (fun n => value n (u n)) x

def Doubles (u : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i < j → 1 < u i → 1 < u j → 2*i ≤ j

/-- The specific rational targets used to test the shift bound. -/
def gap (n : ℕ) : ℝ := ordinary n - 1 / 8 ^ n

def z (n : ℕ) : ℝ := (1/2 : ℝ) ^ n

theorem zp (n : ℕ) : 0 < z n := by unfold z; positivity
theorem za {n m : ℕ} (h : n ≤ m) : z m ≤ z n :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem zs (n : ℕ) : z (n+1) = z n / 2 := by unfold z; rw [pow_succ]; ring

theorem zinv (n : ℕ) : z n * 2^n = 1 := by
  unfold z
  rw [← mul_pow]
  norm_num

theorem zlim : Tendsto z atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem fraction {n : ℕ} {b : ℝ} (h : b * z n < 1) :
    1 / (2^n - b) = z n / (1 - b * z n) := by
  have hz := zp n
  have h' : 0 < (2:ℝ)^n - b := by
    apply pos_of_mul_pos_left _ hz.le
    nlinarith [zinv n]
  apply (div_eq_div_iff h'.ne' (by linarith : 1 - b * z n ≠ 0)).mpr
  nlinarith [zinv n]

theorem zhalf {n : ℕ} (hn : 1 ≤ n) : z n ≤ 1/2 := by
  simpa [z] using za hn

theorem ord_eq {n : ℕ} (hn : 1 ≤ n) : ordinary n = z n / (1 - z n) := by
  unfold ordinary
  rw [fraction (by linarith [zhalf hn] : 1 * z n < 1), one_mul]

theorem ord_bounds {n : ℕ} (hn : 1 ≤ n) :
    z n + z n ^ 2 ≤ ordinary n ∧ ordinary n ≤ 2 * z n := by
  rw [ord_eq hn]
  have h := zhalf hn
  have h' : 0 < 1 - z n := by linarith
  constructor
  · rw [le_div_iff₀ h']
    nlinarith [pow_pos (zp n) 3]
  · rw [div_le_iff₀ h']
    nlinarith [zp n]

theorem geo (n : ℕ) : HasSum (fun i => z (i + (n+1))) (z n) := by
  have h := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)).mul_right (z (n+1))
  simp only [z, pow_add] at h ⊢
  convert h using 1
  ring

theorem squares (n : ℕ) : HasSum (fun i => z (i + (n+1)) ^ 2) (z n ^ 2 / 3) := by
  have h := (hasSum_geometric_of_lt_one (r := ((1:ℝ)/2)^2) (by norm_num) (by norm_num)).mul_right (z (n+1)^2)
  simp only [z, pow_add, mul_pow, ← pow_mul] at h ⊢
  convert h using 1
  · ext i
    rw [Nat.mul_comm 2 i]
  · ring

theorem tailSum (n : ℕ) : HasSum (fun i => ordinary (i + (n+1))) (tail n) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ ((geo n).mul_left 2).summable
  · intro i
    exact le_trans (by have := zp (i+(n+1)); positivity) (ord_bounds (n := i+(n+1)) (by omega)).1
  · exact fun i => (ord_bounds (n := i+(n+1)) (by omega)).2

theorem tail_bounds (n : ℕ) : z n + z n ^ 2 / 3 ≤ tail n ∧ tail n ≤ 2 * z n := by
  constructor
  · exact hasSum_le (fun i => (ord_bounds (n := i+(n+1)) (by omega)).1)
      ((geo n).add (squares n)) (tailSum n)
  · exact hasSum_le (fun i => (ord_bounds (n := i+(n+1)) (by omega)).2)
      (tailSum n) ((geo n).mul_left 2)

theorem tailStep (n : ℕ) : tail n = ordinary (n+1) + tail (n+1) := by
  have h := (hasSum_nat_add_iff' 1).mpr (tailSum n)
  simp only [Finset.sum_range_one, zero_add, add_assoc, Nat.add_comm 1 (n + 1)] at h
  have e := h.unique (tailSum (n+1))
  linarith

end MersenneShifts
