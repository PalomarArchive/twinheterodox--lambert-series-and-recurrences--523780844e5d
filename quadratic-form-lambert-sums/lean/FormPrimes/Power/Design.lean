module

public import FormPrimes.Power.Failures

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular.Settings
open Real

/-- The lengths common to both searches. -/
structure Design (s : Settings) (r l : ℕ) : Prop where
  z : 2 ≤ s.Z
  log : 40000 ≤ log s.Z
  n : 2 ≤ s.n
  D : 0 < s.D
  many : 4*s.m ≤ s.J
  J : 10000000000*s.n ≤ s.J
  nJ : s.n ≤ s.J
  d : s.J^8 ≤ s.d
  length : l = s.J^4*s.d
  power : s.power = 1024*(s.D+s.A+1)
  level : s.level = 8*l
  k : s.k = 8*s.level
  ell : s.ell = s.J^8
  aux : s.aux = s.J^10
  w : s.w = 8*s.aux
  K : s.K = (2*s.power+2*r)*l
  H : s.H = s.K*⌈16*Real.log s.Z⌉₊
  W : s.W = ⌈s.Z^l⌉₊
  L : s.L = s.W^s.power

namespace Design
variable {s : Settings} {r l : ℕ} (h : s.Design r l)
include h

theorem large : 10000000000 ≤ s.J := by have := h.n;have := h.J;omega
theorem pos : 0 < s.J := by have := h.large;omega
theorem hz : 1 < s.Z := one_lt_two.trans_le h.z
theorem hz0 : 0 < s.Z := zero_lt_one.trans h.hz
theorem minD : 0 < s.d := (pow_pos h.pos _).trans_le h.d
theorem minL : s.J^12 ≤ l := by
  rw [h.length,show 12 = 4+8 by rfl,pow_add];exact Nat.mul_le_mul_left _ h.d
theorem long : s.J ≤ l := (Nat.le_self_pow (by decide : 12 ≠ 0) _).trans h.minL
theorem len : 0 < l := h.pos.trans_le h.long
theorem maxK : l ≤ s.K := by
  rw [h.K,h.power];exact Nat.le_mul_of_pos_left _ (by omega)
theorem ell_aux : s.ell ≤ s.aux := by
  rw [h.ell,h.aux];exact Nat.pow_le_pow_right h.pos (by decide)
theorem aux_len : s.aux ≤ l := by
  rw [h.aux];exact (Nat.pow_le_pow_right h.pos (by decide : 10 ≤ 12)).trans h.minL
theorem minE : s.J ≤ s.ell := by rw [h.ell];exact Nat.le_self_pow (by decide) _

theorem marks : s.marks ≤ s.J^5 := by
  have hb : s.marks ≤ 16*s.J^4 := board_bound ..
  rw [pow_succ' s.J 4];exact hb.trans (Nat.mul_le_mul_right _ (by have := h.large;omega))

theorem height : s.height ≤ s.J^7 := by
  have hi : 2 ≤ s.J := by have := h.large;omega
  unfold Settings.height
  calc
    _ ≤ s.J*s.J*s.J^5 := Nat.mul_le_mul (Nat.mul_le_mul hi h.nJ) h.marks
    _ = _ := by ring

theorem height_room : 8*(s.height+2) ≤ s.ell := by
  have ht : 16 ≤ s.J := by have := h.large;omega
  have hp := Nat.le_self_pow (by decide : 7 ≠ 0) s.J
  rw [h.ell,pow_succ' s.J 7]
  have := h.height
  exact le_trans (b:=16*s.J^7) (by omega) (Nat.mul_le_mul_right _ ht)

theorem draws : 10000000*s.n*(2*(s.height+2)+s.height) ≤ s.aux := by
  have ht := h.height_room
  rw [h.aux,show (10:ℕ) = 1+9 by rfl,pow_add,pow_one]
  have hw := h.J
  exact Nat.mul_le_mul (by omega) (le_trans (b:=s.ell) (by omega)
    (by rw [h.ell]; exact Nat.pow_le_pow_right h.pos (by decide)))

theorem nodes : s.nodes ≤ s.J^6 := by
  have hi : 2 ≤ s.J := by have := h.large;omega
  have hj : s.J+1 ≤ s.J^2 := by rw [sq];nlinarith
  have hk : s.n*s.J+1 ≤ s.J^3 := by
    rw [pow_succ' s.J 2]
    have hh := Nat.mul_le_mul_right s.J h.nJ
    nlinarith [Nat.mul_le_mul_right (s.J^2) hi]
  unfold Settings.nodes
  rw [indices_card]
  exact (Nat.mul_le_mul hi (Nat.mul_le_mul hj hk)).trans (by apply le_of_eq;ring)
end Design
end Modular.Settings
end PowerClasses
