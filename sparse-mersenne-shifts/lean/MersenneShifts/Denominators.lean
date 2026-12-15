module
public import MersenneShifts.Approximations
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts.Restoration
variable {a : ℕ → ℕ}

/-- The LCM after position k, measured in units of the reciprocal tail bound. -/
def weight (a : ℕ → ℕ) (k : ℕ) := (common a (k+1):ℝ) / 4^(2*a k)

theorem cost {d t s r : ℕ} (hd : 0 < d) (ht : 3 ≤ t)
    (hs : 4^(t-1+2*s)*r ≤ Nat.gcd d (A t)*4^(2*t)) :
    (r:ℝ)*((Nat.lcm d (A t):ℝ) / 4^(2*t)) ≤ (d:ℝ) / 4^(2*s) := by
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  suffices r * Nat.lcm d (A t) * 4^(2*s) ≤ d * 4^(2*t) by exact_mod_cast this
  apply Nat.le_of_mul_le_mul_left _ (Nat.gcd_pos_of_pos_left (A t) hd)
  calc
    _ = d * (A t * 4^(2*s) * r) := by
      rw [show Nat.gcd d (A t) * (r * Nat.lcm d (A t) * 4^(2*s)) =
        Nat.gcd d (A t) * Nat.lcm d (A t) * (4^(2*s)*r) by ring, Nat.gcd_mul_lcm]
      ring
    _ ≤ d * (4^(t-1) * 4^(2*s)*r) := by gcongr; exact abnd ht
    _ ≤ d * (Nat.gcd d (A t)*4^(2*t)) := by rw [← pow_add]; exact Nat.mul_le_mul_left _ hs
    _ = _ := by ring

theorem close_gcd {s t d : ℕ} (hs : 6 ≤ s) (ht : t+2 = 2*s) (hd : A s ∣ d) :
    8 ≤ Nat.gcd d (A t) := by
  have hu : 16 ≤ 2^(s-2) := Nat.pow_le_pow_right (n:=2) (by decide) (show 4 ≤ s-2 by omega)
  have dv : 2^(s-2)-1 ∣ 2^(t-2)-1 := Nat.pow_sub_one_dvd_pow_sub_one 2 ⟨2,by omega⟩
  have hq : 0 < A t := apos (by omega)
  apply le_trans (show 8 ≤ 2^(s-2)-1 by omega)
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right d hq) (Nat.dvd_gcd
    ((dvd_mul_right _ _).trans hd) (dv.trans (dvd_mul_right _ _)))

theorem step (h : ∀ i, 3 ≤ a i) (sp : ∀ i, 2 * a i ≤ a (i+1) + 2)
    (k : ℕ) (hk : 6 ≤ a k) :
    weight a (k+1) ≤ weight a k ∧
    (2 * weight a (k+1) ≤ weight a k ∨
      (a (k+1)+1 = 2 * a k ∧ Nat.gcd (common a (k+1)) (A (a (k+1))) = 1)) := by
  have hd := cpos h (k+1)
  have hp := Nat.gcd_pos_of_pos_left (A (a (k+1))) hd
  have hs := sp k
  have hnext := h (k+1)
  have hb : (0:ℝ) ≤ weight a (k+1) := by unfold weight; positivity
  by_cases he : a (k+1)+1 = 2*a k
  · have c : (Nat.gcd (common a (k+1)) (A (a (k+1))):ℝ)*weight a (k+1) ≤ weight a k := by
      apply cost hd hnext
      rw [show a (k+1)-1+2*a k = 2*a (k+1) by omega, mul_comm]
    rcases eq_or_lt_of_le (show 1 ≤ Nat.gcd (common a (k+1)) (A (a (k+1))) from hp) with hg|hg
    · rw [← hg, Nat.cast_one,one_mul] at c
      exact ⟨c,Or.inr ⟨he,hg.symm⟩⟩
    · have hg' : (2:ℝ) ≤ Nat.gcd (common a (k+1)) (A (a (k+1))) := by
        exact_mod_cast (show 2 ≤ Nat.gcd (common a (k+1)) (A (a (k+1))) from hg)
      have hf := (mul_le_mul_of_nonneg_right hg' hb).trans c
      exact ⟨by linarith,Or.inl hf⟩
  have hd2 : (↑(2:ℕ):ℝ)*weight a (k+1) ≤ weight a k := by
    apply cost hd hnext
    by_cases he' : a (k+1)+2 = 2*a k
    · have hdv := close_gcd hk he' (cdvd (a:=a) (Nat.lt_succ_self k))
      rw [show a (k+1)-1+2*a k = 2*a (k+1)+1 by omega,pow_succ]
      nlinarith [Nat.mul_le_mul_right (4^(2*a (k+1))) hdv]
    · calc
        _ ≤ 4^(a (k+1)-1+2*a k)*4 := by gcongr; decide
        _ ≤ 4^(2*a (k+1)) := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ _ := Nat.le_mul_of_pos_left _ hp
  norm_num at hd2
  exact ⟨by linarith, Or.inl hd2⟩

end MersenneShifts.Restoration
