module

public import SparseLambert.Rational

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem subseries_converges (b : ℕ) (A : Set ℕ) (hb : 2 ≤ b) :
    Summable (A.indicator (fun j => 1/((b:ℝ)^j-1))) := by
  have h : (1:ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hg := (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h)).mul_left 2
  apply Summable.of_nonneg_of_le _ _ hg
  · intro j
    by_cases hj : j ∈ A
    · rw [Set.indicator_of_mem hj]
      simpa [kernel] using nonnegative b j 0 hb
    rw [Set.indicator_of_notMem hj]
  · intro j
    by_cases hj : j ∈ A
    · rw [Set.indicator_of_mem hj]
      by_cases hz : j = 0
      · simp [hz]
      rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity : (0:ℝ)<(b:ℝ)^j)]
      simpa [kernel] using (scaled b j 0 hb (by omega)).2
    rw [Set.indicator_of_notMem hj]; positivity

theorem difference (b : ℕ) (A B : Set ℕ) (hb : 2 ≤ b)
    (hs : Summable ((symmDiff A B).indicator (fun j => (1:ℝ)/j))) :
    (∃ q : ℚ, subseries b A - subseries b B = q) ↔ (symmDiff A B).Finite := by
  classical
  let a := fun e => (if e ∈ A then 1 else 0 : ℤ) - (if e ∈ B then 1 else 0)
  have ha : mass a = (symmDiff A B).indicator (fun j => (1:ℝ)/j) := by
    funext e
    by_cases h : e ∈ A <;> by_cases k : e ∈ B <;>
      simp [Set.indicator,Set.mem_symmDiff,h,k,a,mass]
  have hsupp : {e | a e ≠ 0} = symmDiff A B := by
    ext e
    by_cases h : e ∈ A <;> by_cases k : e ∈ B <;>
      simp [Set.mem_symmDiff,h,k,a]
  have hv : subseries b A - subseries b B = value b a := by
    rw [subseries,subseries,← (subseries_converges b A hb).tsum_sub (subseries_converges b B hb)]
    apply tsum_congr
    intro e
    by_cases h : e ∈ A <;> by_cases k : e ∈ B <;>
      simp [Set.indicator,h,k,a,neg_div]
  rw [hv, rational_iff b a hb (ha.symm ▸ hs),hsupp]

end SparseLambert
