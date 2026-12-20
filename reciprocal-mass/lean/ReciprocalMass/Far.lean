module

public import ReciprocalMass.Loss

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve.Reading
open Finset Real Scale
open scoped Classical

variable (A : Reading) {v j C : ℕ}

theorem shifted (hj : 0 < j) (hv : 0 < v) :
    A.hits A.site j v ≤ (A.M+j) * unitMass v := by
  have hp : 0 ≤ A.M + j := by have := A.Mlarge; positivity
  have h := divisible_count (I := range A.R) (f := fun n => n+j) (R := ⌊A.M+j⌋₊) hv
    (fun n hn => by
      have h₁ : (n:ℝ) < A.R := by exact_mod_cast mem_range.mp hn
      exact ⟨by omega,Nat.le_floor (by push_cast; linarith [A.Rupper,A.Mlarge])⟩)
    (fun _ _ _ _ he => Nat.add_right_cancel he)
  rw [unitMass,mul_one_div,le_div_iff₀ (by positivity),mul_comm]
  refine le_trans ?_ (h.trans (Nat.floor_le hp))
  unfold Window.hits Window.count
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => ?_) (by positivity)
  rw [mark_pair]
  exact mark_le And.right

theorem full_range (j : ℕ) :
    (A.M+j) * (1+log (A.M+j)) ≤ A.base * (2*cap A.C j*exp (2*A.t)) := by
  have hM : 1 ≤ A.M := by linarith [A.Mlarge]
  have hM' := zero_lt_one.trans_le hM
  have he : 1 ≤ exp A.t := one_le_exp A.tpos.le
  have hj : 1 ≤ (j:ℝ)+1 := by simp
  have hx : 0 < (j:ℝ)+1 := by positivity
  have hi : A.M+j ≤ A.M*(j+1:ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hl : 1+log (A.M+j) ≤ 2*exp A.t*((j:ℝ)+1) := by
    have h := log_le_log (by positivity) hi
    rw [log_mul hM'.ne' hx.ne'] at h
    have hu : log A.M ≤ exp A.t := by
      rw [Window.M,radius,log_exp]
      exact exp_le_exp.mpr A.upper
    nlinarith [log_le_sub_one_of_pos hx,Nat.cast_nonneg (α := ℝ) j]
  have hq : A.M ≤ A.base*exp (A.t/20) := by
    have hb := A.base_large
    rw [neg_div,exp_neg,← div_eq_mul_inv] at hb
    exact (div_le_iff₀ (exp_pos _)).mp hb
  have h' : ((j:ℝ)+1)^2 ≤ cap A.C j :=
    (pow_le_pow_right₀ hj (show 2 ≤ 3 by decide)).trans
      (le_mul_of_one_le_left (by positivity) A.const)
  have hm : exp (A.t/20)*exp A.t ≤ exp (2*A.t) := by
    rw [← exp_add,exp_le_exp]; linarith [A.tpos]
  have hb := A.base_pos
  refine le_trans (mul_le_mul_of_nonneg_left hl (by positivity)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right
    (hi.trans (mul_le_mul_of_nonneg_right hq hx.le)) (by positivity)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 2))
      hm (by positivity) (by have := A.cap_ge j; positivity)) hb.le)
  exact le_of_eq (by ring)

theorem loss_far (ha : ∀ d, |A.coeff d| ≤ C) (hj : A.H < j) :
    A.count A.site (A.loss j) ≤ C * (A.base * (2*cap A.C j*exp (2*A.t))) := by
  have h₀ := Nat.zero_lt_of_lt hj
  have hx : 1 ≤ A.M+j := by linarith [A.Mlarge,Nat.cast_nonneg (α := ℝ) j]
  let F := Icc 1 ⌊A.M+j⌋₊
  refine le_trans (A.from_hits ha h₀ F (fun _ _ _ => Or.inr
    (ite_eq_right (not_le.mpr (A.shortH.trans_lt hj)))) ?_) (mul_le_mul_of_nonneg_left ?_
      (by positivity))
  · intro n hn _ v hv _ _
    have hn' : (n:ℝ) < A.R := by exact_mod_cast mem_range.mp hn
    have he : (v:ℝ) ≤ ↑(n+j:ℕ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hv).2) (Nat.mem_divisors.mp hv).1
    push_cast at he
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hv,Nat.le_floor
      (by linarith [A.Rupper,A.Mlarge])⟩
  refine le_trans (sum_le_sum fun v hv => A.shifted h₀ (mem_Icc.mp hv).1) ?_
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hx)) (A.full_range j)
  have h := harmonic_floor_le_one_add_log _ hx
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h
  simpa only [F,unitMass,Rat.cast_inv,Rat.cast_natCast,one_div] using h

end ReciprocalMass.Sieve.Reading
