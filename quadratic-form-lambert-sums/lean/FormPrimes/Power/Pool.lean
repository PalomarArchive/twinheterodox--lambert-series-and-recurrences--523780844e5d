module

public import FormPrimes.Power.Tolerance

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular.Screening
open Real

variable {κ ι : Type} {D Q W : ℕ} {T : Finset ι} {y : ι → ℕ} {B F C : ℝ}
    (R : Screening κ D)

def survives (n : ℕ) := ∀ p ∈ R.primes, (n:ZMod p) ∉ R.rules p

def pool (T : Finset ι) (y : ι → ℕ) := T.filter fun v => R.survives (y v)

structure Conditions (R : Screening κ D) (T : Finset ι) (y : ι → ℕ)
    (Q W : ℕ) (F B : ℝ) : Prop where
  unit : ∀ v ∈ T, (y v).Coprime (packet R.primes)
  coprime : (packet R.primes).Coprime Q
  budget : (8*B)^2 ≤ R.L
  pos : 0 < B
  cap : (W:ℝ)^2*exp (4096*R.t) ≤ F
  size : log ((W:ℝ)^2) ≤ (R.L:ℝ)^2*R.t
  width : 2 ≤ W

variable {R} (u : Law T y Q F B) (h : R.Conditions T y Q W F B)
include u h

theorem many : vol R.rules R.primes/2*T.card ≤ ((R.pool T y).card:ℝ) := by
  have hW : (1:ℝ) ≤ W := by exact_mod_cast (show 1 ≤ W by linarith [h.width])
  have hr := (le_mul_of_one_le_left (exp_pos (4096*R.t)).le
    (one_le_pow₀ hW (n:=2))).trans h.cap
  have hp (p) (hp : p ∈ R.primes) : 8*B ≤ (p:ℝ)^(1/4:ℝ) := by
    rw [show (1/4:ℝ)=1/2*(1/2) by norm_num,rpow_mul (by positivity),
      ← sqrt_eq_rpow,← sqrt_eq_rpow]
    have hb := h.pos
    exact (le_sqrt (by positivity) (by positivity)).mpr (h.budget.trans
      ((le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast (R.spec hp).2.1.le)))
  have he := u.survival (stratified R.legal R.time).2 R.legal.fit h.unit h.coprime hp h.pos hr
  apply he.trans
  rw [pool,← count_mark]
  exact le_rfl

theorem lower : exp (-512*√R.t)/2*T.card ≤ ((R.pool T y).card:ℝ) :=
  le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (stratified R.legal R.time).1 (by norm_num)) (by positivity))
    (many u h)

theorem populated : (R.pool T y).Nonempty := by
  have hp := card_pos.mpr u.nonempty
  have he := lower u h
  have h₁ : (0:ℝ) < (R.pool T y).card := lt_of_lt_of_le (by positivity) he
  exact card_pos.mp (by exact_mod_cast h₁)

theorem mean (hc : Law.LiftBound D C) {x : κ} {i : ℕ} (hx : x ∈ R.keys)
    (hi : i ∈ Icc 1 R.H)
    (hu : ∀ v ∈ T, (y v).Coprime (R.row x i).constant.natAbs)
    (ha : ∀ v ∈ T, ((R.row x i).value (y v)).natAbs.Coprime Q) :
    ∑ v ∈ R.pool T y, ((R.row x i).tally W (y v):ℝ) ≤
      4*C*factorCost D (R.cutoff i)*B*(R.pool T y).card := by
  have ht := R.time
  have hb := h.pos
  have hc' := hc.1
  have hk := (mem_Icc.mp hi).1
  have hh : log ((W:ℝ)^2) ≤ (R.cutoff i:ℝ)*R.t :=
    h.size.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast R.cutoff_le hk) (by linarith))
  have hv := u.tally R.legal R.time R.pos hc h.unit h.coprime h.cap hb.le
    (R.cutoff_pos hk) hh (R.protect hx hi) hu ha
  rw [pool,sum_filter]
  have he (v) : (if R.survives (y v) then ((R.row x i).tally W (y v):ℝ) else 0) =
      ((R.row x i).tally W (y v):ℝ)*allow R.rules R.primes (y v) := by
    change _ = _ * mark (R.survives (y v))
    by_cases h₁ : R.survives (y v) <;> simp [h₁]
  simp_rw [he]
  exact hv.trans (le_trans (by apply le_of_eq; ring)
    (mul_le_mul_of_nonneg_left (many u h)
      (show 0 ≤ 4*C*factorCost D (R.cutoff i)*B by
        have : 0 < C := by linarith
        unfold factorCost;positivity)))

end Modular.Screening

end PowerClasses
