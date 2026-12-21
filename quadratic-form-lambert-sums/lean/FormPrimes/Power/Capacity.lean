module

public import FormPrimes.Power.Design

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular.Settings.Design
open Real
variable {s : Settings} {r l : ℕ} (h : s.Design r l)
include h

theorem width_low : s.Z^l ≤ s.W := by rw [h.W];exact Nat.le_ceil _
theorem width : 2 ≤ s.W := by
  have hw := h.z.trans ((le_self_pow₀ h.hz.le h.len.ne').trans h.width_low)
  exact_mod_cast hw

theorem width_high : (s.W:ℝ) ≤ s.Z^(2*l) := by
  rw [h.W,mul_comm,pow_mul]
  have hh := h.z.trans (le_self_pow₀ h.hz.le h.len.ne')
  exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ s.Z^l)).le.trans (by nlinarith)

theorem patch_low : s.Z^(s.power*l) ≤ s.L := by
  rw [h.L,Nat.cast_pow,mul_comm,pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg h.hz0.le _) h.width_low _

theorem patch_high : (s.L:ℝ) ≤ s.Z^(2*s.power*l) := by
  rw [h.L,Nat.cast_pow,show 2*s.power*l = 2*l*s.power by ring,pow_mul]
  exact pow_le_pow_left₀ (by positivity) h.width_high _

theorem patch : (s.L:ℝ) ≤ s.Z^s.K :=
  h.patch_high.trans (pow_le_pow_right₀ h.hz.le (by rw [h.K];exact Nat.mul_le_mul_right _ (by omega)))

theorem starts : s.Z^s.A ≤ s.L := by
  apply le_trans _ h.patch_low
  exact pow_le_pow_right₀ h.hz.le ((show s.A ≤ s.power by rw [h.power];omega).trans
    (Nat.le_mul_of_pos_right _ h.len))

theorem double (i : ℕ) : (2*s.Z)^i ≤ s.Z^(2*i) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) h.hz0.le) (by rw [sq];exact mul_le_mul_of_nonneg_right h.z h.hz0.le) _

theorem search : (2*s.Z)^r*s.L ≤ s.Z^s.K := by
  have := h.hz0
  apply le_trans (mul_le_mul (h.double _) h.patch_high (by positivity) (by positivity))
  rw [← pow_add,h.K,add_mul]
  exact pow_le_pow_right₀ h.hz.le (by have := Nat.le_mul_of_pos_right (2*r) h.len;omega)

theorem window : 4*s.J ≤ s.H := by
  have hd : 4 ≤ ⌈16*Real.log s.Z⌉₊ := by
    exact_mod_cast (le_trans (b:=16*Real.log s.Z) (by linarith [h.log] : (4:ℝ) ≤ _) (Nat.le_ceil _))
  rw [h.H,mul_comm]
  exact Nat.mul_le_mul (h.long.trans h.maxK) hd

theorem far (hh : (s.H:ℝ) < s.Z) : (s.L:ℝ)+s.H+4 ≤ (5/4:ℝ)^s.H := by
  have hz := h.hz
  have hk : 0 < s.K := h.len.trans_le h.maxK
  have ht := le_self_pow₀ hz.le hk.ne'
  have he : s.Z^(2*s.K) ≤ (5/4:ℝ)^s.H := by
    have hh' : 1/8 ≤ Real.log (5/4) := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<5/4)]
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow,h.H]
    push_cast
    have hl := Nat.le_ceil (16*Real.log s.Z)
    calc
      _ = (s.K:ℝ)*(16*Real.log s.Z)*(1/8) := by ring
      _ ≤ _ := by have := h.log;gcongr
  apply le_trans _ he
  have hv : 4 ≤ s.Z := by linarith [h.log, Real.log_le_sub_one_of_pos h.hz0]
  rw [mul_comm,pow_mul]
  nlinarith [h.patch]

theorem capacity : 2*s.w*(s.n*s.J)+(s.A+2*s.d*s.D+2*s.k*s.D+1)+1 ≤ s.power*l := by
  have hp : 1 ≤ l := h.len
  have hd : s.d ≤ l := by rw [h.length];exact Nat.le_mul_of_pos_left _ (pow_pos h.pos _)
  have hw : 2*s.w*(s.n*s.J) ≤ 16*l := by
    rw [h.w,h.aux]
    calc
      _ ≤ 2*(8*s.J^10)*(s.J*s.J) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.nJ)
      _ = 16*s.J^12 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h.minL
  rw [h.power,h.k,h.level]
  have ha := Nat.le_mul_of_pos_right s.A hp
  have hs := Nat.mul_le_mul_right s.D hd
  nlinarith [Nat.zero_le (s.D*l),Nat.zero_le (s.A*l)]

theorem plus {v : ℝ} {i : ℕ} (hv : v ≤ s.Z^i) (hi : 0 < i)
    {u : ℝ} (hu : u ≤ s.Z) : v+u ≤ s.Z^(i+1) := by
  rw [pow_succ]
  nlinarith [le_self_pow₀ h.hz.le hi.ne',h.z]

theorem scale (hh : (s.H:ℝ) < s.Z) :
    ((2*s.Z)^s.w)^(s.n*s.J) *
    (s.Z^s.A * ((2*s.Z)^s.d)^s.D * ((2*s.Z)^s.k)^s.D + s.J) + s.H ≤ s.L := by
  have := h.hz0
  have hd := h.D
  have hp := h.minD
  have hi : (s.J:ℝ) ≤ s.Z := le_trans (Nat.cast_le.mpr (by have := h.window;omega)) hh.le
  have hw (i j : ℕ) : ((2*s.Z)^i)^j ≤ s.Z^(2*i*j) := by
    rw [pow_mul s.Z];exact pow_le_pow_left₀ (by positivity) (h.double _) _
  have hs := mul_le_mul (mul_le_mul_of_nonneg_left (hw s.d s.D)
    (pow_nonneg this.le s.A)) (hw s.k s.D) (by positivity) (by positivity)
  rw [← pow_add,← pow_add] at hs
  have he := mul_le_mul (hw s.w (s.n*s.J)) (h.plus hs (by positivity) hi)
    (by positivity) (by positivity)
  rw [← pow_add] at he
  exact (h.plus he (by positivity) hh.le).trans
    ((pow_le_pow_right₀ h.hz.le h.capacity).trans h.patch_low)
end Modular.Settings.Design
end PowerClasses
