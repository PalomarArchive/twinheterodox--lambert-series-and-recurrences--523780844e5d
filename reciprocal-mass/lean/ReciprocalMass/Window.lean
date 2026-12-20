module

public import ReciprocalMass.Model

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real Scale
open scoped Classical

theorem step_drop {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    exp (-s) ≤ 1-s/2 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp s) (show 0 ≤ 1-s/2 by linarith)]

def width (t : ℝ) := 10 * log t

structure Window extends Model where
  u : ℝ
  lower : t/2 ≤ u
  upper : u ≤ t
  margin : width t + log (2*t) ≤ t/4
  high : (Z:ℝ) ≤ exp (2*t)
  pos : 0 < W
  small : (W:ℝ) ≤ exp (t/100)
  prime : ∀ p : ℕ, p.Prime → D < p → W.Coprime p
  zones : Zone U (dues d J W) (1/16) (u-width t)

namespace Window
variable (A : Window) {s : ℝ}

def z := A.u - width A.t
def M := radius A.u
def R := ⌊A.M/2⌋₊
def base := (A.R:ℝ)/A.W * A.level A.z

theorem tpos : 0 < A.t := by linarith [A.large]
theorem Wpos : 0 < (A.W:ℝ) := by exact_mod_cast A.pos
theorem wpos : 0 ≤ width A.t :=
  mul_nonneg (by norm_num) (log_nonneg (by linarith [A.large]))
theorem zle : A.z ≤ A.t := (sub_le_self _ A.wpos).trans A.upper

theorem Mlarge : 6 ≤ A.M := by
  unfold M radius
  linarith [A.lower,A.large,add_one_le_exp A.u,add_one_le_exp (exp A.u)]

theorem Rlower : A.M ≤ 3*(A.R:ℝ) := by
  linarith [Nat.lt_floor_add_one (A.M/2),A.Mlarge,show (A.R:ℝ) = ⌊A.M/2⌋₊ from rfl]

theorem Rupper : (A.R:ℝ) ≤ A.M/2 := Nat.floor_le (by linarith [A.Mlarge])

theorem Rpos : 0 < (A.R:ℝ) := by linarith [A.Rlower,A.Mlarge]

theorem span (hs : s ≤ A.t/4) : 2*A.t ≤ exp (A.z-s) := by
  have := A.tpos
  rw [← log_le_iff_le_exp (by positivity)]
  unfold z
  linarith [A.lower,A.margin]

theorem zhigh (hs : s ≤ A.t/4) : (A.Z:ℝ) ≤ radius (A.z-s) :=
  A.high.trans (exp_le_exp.mpr (A.span hs))

theorem stretch : exp (A.u-s) = A.t^10 * exp (A.z-s) := by
  have he : exp (width A.t) = A.t^10 := by
    rw [width,show (10:ℝ) = ↑(10:ℕ) by norm_num,exp_nat_mul,exp_log A.tpos]
  rw [show A.u-s = width A.t+(A.z-s) by unfold z; ring,exp_add,he]

theorem log_room (hs : s ≤ A.t/4) :
    A.t^5 * log ↑⌊radius (A.z-s)⌋₊ / 8 ≤ exp (A.u-s) / 8 := by
  have hy : 0 < ⌊radius (A.z-s)⌋₊ := by
    have h := (Nat.le_floor (A.zhigh hs))
    exact (show 0 < A.Z by have := A.medium_size; omega).trans_le h
  have hx := log_le_log (by positivity) (Nat.floor_le (show 0 ≤ radius (A.z-s) by
    unfold radius; positivity))
  rw [radius,log_exp] at hx
  rw [A.stretch]
  have := A.tpos
  refine div_le_div_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ A.t^5)) ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [A.large]) (by decide))
    (exp_pos _).le

theorem room {N : ℕ} (hn : 0 < N) (h₀ : 0 ≤ s) (hs : s ≤ A.t/4)
    (hN : (N:ℝ) ≤ (A.W:ℝ) * radius (A.u-exp (-s))) :
    Room A.t ⌊radius (A.z-s)⌋₊ A.R N := by
  have hg : 2*A.t ≤ exp (A.u-s) :=
    (A.span hs).trans (exp_le_exp.mpr (by unfold z; linarith [A.wpos]))
  have hx : exp (A.u-exp (-s)) ≤ exp A.u - exp (A.u-s)/2 := by
    rw [sub_eq_add_neg,exp_add,sub_eq_add_neg A.u s,exp_add]
    linarith only [mul_le_mul_of_nonneg_left (step_drop (exp_pos (-s)).le
      (exp_le_one_iff.mpr (by linarith))) (exp_pos A.u).le]
  rw [Room,le_div_iff₀ (by positivity),← mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<3)]
  refine le_trans ?_ A.Rlower
  refine le_trans (mul_le_mul (show 3 ≤ exp 2 by linarith [add_one_le_exp 2])
    (mul_le_mul (exp_le_exp.mpr (A.log_room hs)) (hN.trans (mul_le_mul_of_nonneg_right
      A.small (show 0 ≤ radius (A.u-exp (-s)) by unfold radius; positivity)))
      (by positivity) (exp_pos _).le) (by positivity) (exp_pos _).le) ?_
  simp only [M,radius,← exp_add,exp_le_exp]
  linarith only [hg,hx,A.large]

theorem room_start : Room A.t ⌊radius A.z⌋₊ A.R A.W := by
  have h := A.room A.pos le_rfl (show (0:ℝ) ≤ A.t/4 by linarith [A.large])
    (le_mul_of_one_le_right (by positivity) (radius_gt _).le)
  simpa only [sub_zero] using h

theorem base_large : A.M * exp (-A.t/20) ≤ A.base := by
  have he : 3 * exp (-A.t/20) * (A.W:ℝ) ≤ exp (-A.t/50) := by
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
      (show (3:ℝ) ≤ exp 2 by linarith [add_one_le_exp 2]) (exp_pos _).le)
      A.small (by positivity) (by positivity)) ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith [A.large]
  refine le_trans (mul_le_mul_of_nonneg_right A.Rlower (exp_pos _).le) ?_
  rw [base,mul_right_comm, mul_comm _ (A.R:ℝ),div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ A.Wpos).mpr (he.trans (A.level_floor A.z)))
    (by positivity)

theorem base_pos : 0 < A.base :=
  lt_of_lt_of_le (mul_pos (by linarith [A.Mlarge]) (exp_pos _)) A.base_large

end Window
end ReciprocalMass.Sieve
