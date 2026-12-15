module
public import MersenneShifts.Approximations
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
open Filter Topology Asymptotics
noncomputable section
namespace MersenneShifts.Restoration
variable {a : ℕ → ℕ}

/-- A large jump relative to the sum of all earlier indices, with any fixed overhead. -/
theorem jump (h : ∀ i, 3 ≤ a i)
    (hs : (fun i : ℕ => (i:ℝ)+1) =o[atTop] (fun i => Real.log (a i))) (D d : ℕ) :
    ∃ k, (D + ∑ i ∈ Finset.range k, a i) * d + 2 < a k := by
  by_contra! bad
  let B := D + 2
  let b := d + 2
  have hb : 1 ≤ b := by unfold b; omega
  have hB : 1 ≤ B := by unfold B; omega
  have hS (k : ℕ) : B + ∑ i ∈ Finset.range k, a i ≤ B * b^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ, ← mul_assoc]
      apply le_trans _ (Nat.mul_le_mul_right _ ih)
      unfold B b
      nlinarith [bad k,Nat.zero_le (∑ i ∈ Finset.range k, a i)]
  let c := Real.log B + Real.log b + 1
  have lB := Real.log_nonneg (show (1:ℝ) ≤ B by exact_mod_cast hB)
  have lb := Real.log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast hb)
  have hc : 0 < c := by unfold c; linarith
  obtain ⟨k,hk⟩ := (hs.bound (inv_pos.mpr hc)).exists
  have hk1 : (1:ℝ) ≤ a k := by exact_mod_cast (show 1 ≤ a k by have := h k; omega)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hk1),
    abs_of_nonneg (show 0 ≤ (k:ℝ)+1 by positivity)] at hk
  rw [← div_eq_inv_mul, le_div_iff₀ hc] at hk
  have hg : a k ≤ B * b^(k+1) := by
    apply le_trans _ (hS (k+1))
    rw [Finset.sum_range_succ]
    omega
  have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one hk1)
    (show (a k:ℝ) ≤ (B:ℝ) * b^(k+1) by exact_mod_cast hg)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hlog
  push_cast at hlog
  unfold c at hk
  nlinarith [mul_nonneg (show (0:ℝ) ≤ k by positivity) lB]

theorem liouville_diff (h : ∀ i, 3 ≤ a i) (ha : StrictMono a)
    (hs : (fun i : ℕ => (i:ℝ)+1) =o[atTop] (fun i => Real.log (a i))) (x : ℚ) :
    Liouville ((x:ℝ) - ∑' i, correction (a i)) := by
  intro d
  obtain ⟨k,hk⟩ := jump h hs (x.den+1) d
  obtain ⟨p,hp,hu⟩ := approximate h ha x k
  let q := x.den * (4 * common a k)
  have hd := x.den_pos
  have hc := cpos h k
  have hq : 1 < q := by unfold q; nlinarith
  have hqr : 0 < (q:ℝ) := by positivity
  refine ⟨p,(q:ℤ),by exact_mod_cast hq,?_⟩
  rw [Int.cast_natCast]
  change 0 < (p:ℝ)/(q:ℝ) - _ at hp
  refine ⟨(sub_pos.mp hp).ne, ?_⟩
  rw [abs_sub_comm,abs_of_pos hp]
  apply hu.trans_lt
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  have hq' : q ≤ 4^(x.den+1+∑ i ∈ Finset.range k, a i) := by
    rw [pow_add,pow_succ,mul_assoc]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by decide : 1 < 4)).le
      (Nat.mul_le_mul_left _ (cbnd h k))
  have hpow := Nat.pow_lt_pow_right (by decide : 1 < 4) hk
  rw [pow_add, pow_mul,mul_comm] at hpow
  exact_mod_cast (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hq' d)).trans_lt hpow

end MersenneShifts.Restoration
