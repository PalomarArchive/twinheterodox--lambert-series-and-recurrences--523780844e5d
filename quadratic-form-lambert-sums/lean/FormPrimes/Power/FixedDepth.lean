module

public import FormPrimes.Power.Pace

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular
open Real Filter

/-- With depth fixed, one small exponent pays both for the factorial
modulus and for the small-divisor threshold. -/
structure Tiny (D : ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  log : 32*δ*(D:ℝ)^2 ≤ 1
  factorial : 64*δ*Real.log (D.factorial:ℝ) ≤ 1

theorem tiny {t : ℝ} (ht : 0 < t) (D : ℕ) : ∃ δ, δ ≤ t ∧ Tiny D δ := by
  let F := Real.log (D.factorial:ℝ)
  have hf : 0 ≤ F := Real.log_nonneg (by exact_mod_cast D.factorial_pos)
  let δ := min t (1/(32*(D:ℝ)^2+64*F+1))
  have hd : 0 < δ := by unfold δ;positivity
  have hu := (le_div_iff₀ (by positivity : 0 < 32*(D:ℝ)^2+64*F+1)).mp
    (show δ ≤ 1/(32*(D:ℝ)^2+64*F+1) from min_le_right ..)
  refine ⟨δ,min_le_left ..,hd,?_,?_⟩
  · nlinarith [mul_nonneg hd.le hf]
  · change 64*δ*F ≤ _
    nlinarith [mul_nonneg hd.le (sq_nonneg (D:ℝ))]

variable {Z B δ : ℝ} {D : ℕ}

theorem Tiny.pay (h : Tiny D δ) (hz : 1 < Z) (hy : 16 ≤ pace δ Z)
    (hb : 1 ≤ B) (hc : B+1 ≤ pace δ Z) (hd : 0 < D) :
    let a := ⌈B*pace δ Z^5⌉₊^2
    Real.log (a:ℝ) ≤ Real.log Z/2/(D:ℝ)^2 ∧
    ∃ m : ℕ, a ≤ 2^m ∧ (D.factorial:ℝ)^m ≤ Z := by
  intro a
  have hl := Real.log_pos hz
  have he := h.pos
  have hi : 1 ≤ pace δ Z := by linarith
  have hp := zero_lt_one.trans_le hi
  have hh : (a:ℝ) ≤ pace δ Z^12 := by
    unfold a
    rw [Nat.cast_pow,show (12:ℕ) = 6*2 by rfl,pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    apply le_trans (Nat.ceil_lt_add_one (by have := zero_lt_one.trans_le hb;positivity)).le
    rw [pow_succ']
    nlinarith [one_le_pow₀ (n:=5) hi,mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le 5)]
  have hy' : 1 ≤ δ*Real.log Z := by
    have hw := Real.log_le_log (by norm_num) hy
    rw [pace,Real.log_exp] at hw
    have hk : 1 ≤ Real.log 16 := by
      rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
      norm_num
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
    exact hk.trans hw
  have ha : 0 < a := by
    have := zero_lt_one.trans_le hb
    exact pow_pos (Nat.ceil_pos.mpr (by positivity)) _
  have hu := Real.log_le_log (Nat.cast_pos.mpr ha) hh
  rw [Real.log_pow,pace,Real.log_exp] at hu
  norm_num at hu
  constructor
  · rw [le_div_iff₀ (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_right h.log hl.le,mul_pos he hl,
      mul_nonneg (mul_pos he hl).le (sq_nonneg (D:ℝ))]
  let m := ⌈32*δ*Real.log Z⌉₊
  have hm : 32*δ*Real.log Z ≤ m := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 64*δ*Real.log Z :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 32*δ*Real.log Z)).le.trans (by linarith)
  refine ⟨m,?_,?_⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    conv_rhs => rw [Nat.cast_pow,Nat.cast_ofNat]
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_pow]
    have hi' : 1/2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  · have hf : 1 ≤ (D.factorial:ℝ) := by exact_mod_cast D.factorial_pos
    have := zero_lt_one.trans_le hf
    rw [← Real.log_le_log_iff (by positivity) (by linarith),Real.log_pow]
    exact (mul_le_mul_of_nonneg_right hm' (Real.log_nonneg hf)).trans (by
      linarith [mul_le_mul_of_nonneg_right h.factorial hl.le])
end Modular
end PowerClasses
