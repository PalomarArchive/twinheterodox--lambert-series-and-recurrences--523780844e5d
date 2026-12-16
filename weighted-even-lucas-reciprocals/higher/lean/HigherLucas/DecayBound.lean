module

public import HigherLucas.HeightBound

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Real Filter

variable {b ε : ℝ} {m k r A : ℕ}

lemma quadratic_margin (he : 0 < ε) (C D : ℝ) :
    ∀ᶠ k : ℕ in atTop, C*k + D ≤ ε*(k:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((C+|D|)/ε))]
    with k hk hk'
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm : C+|D| ≤ k * ε := (div_le_iff₀ he).mp hk'
  nlinarith [le_abs_self D,mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hk1 (abs_nonneg D)]

def sampleExp (b : ℝ) (k A r : ℕ) :=
  (-2*(2*(k:ℝ)*r+1)*(k*((A:ℝ)-2*r)-1))*log b

lemma sample_power (h : Base b) (hk : 2 ≤ k) (hr : 2*r < A) :
    step b k A r ^ (2*k*r+1) = exp (sampleExp b k A r) := by
  have hl : (degreeShift k A r : ℝ) + 2*k*r + 1 = (k:ℝ)*A := by
    exact_mod_cast (degreeShift_exact hk hr).2
  have hx : (degreeShift k A r : ℝ) = (k:ℝ)*(A-2*(r:ℝ))-1 := by linarith
  rw [←exp_log (by unfold step; have := h.pos; positivity : 0 < step b k A r ^ (2*k*r+1)),
    step,log_pow,log_pow,log_pow,log_inv,hx,sampleExp]
  push_cast
  congr 1
  ring

lemma total_exp (h : Base b) (hr : 0 < r) (hm : r ≤ m) :
    ∀ᶠ k in atTop, Encloses |total b m k r|
      (sampleExp b k (2*m+1) r - log 32)
      (sampleExp b k (2*m+1) r + log (4*16^(2*m+1)+1)) := by
  filter_upwards [total_bounds h hr hm,eventually_ge_atTop 2] with k H hk
  rw [sample_power h hk (by omega)] at H
  rw [Encloses,exp_sub,exp_add,exp_log (by norm_num : (0:ℝ)<32),exp_log (by positivity)]
  exact H

def slope (b : ℝ) (m r : ℕ) :=
  log (diff b 1) + ((8:ℝ)*r-(2*m+1)/2)*log b

theorem form_size (h : Base b) (hr : 0 < r) (hm : r ≤ m) (he : 0 < ε) :
    ∀ᶠ k in atTop, Encloses |clearing b m k * total b m k r|
      ((-(4*log b*directDecay (2*m+1) r)-ε)*(k:ℝ)^2)
      ((-(4*log b*directDecay (2*m+1) r)+ε)*(k:ℝ)^2) := by
  let d := log (diff b 1) + log (2*m).factorial + 2*log b
  filter_upwards [total_exp h hr hm,
    quadratic_margin he (-slope b m r) (-(d+(2*m+1:ℝ)*(2*log (1/4))-log 32)),
    quadratic_margin he (slope b m r) (d-(2*m+1:ℝ)*log (1/4)+log (4*16^(2*m+1)+1))]
    with k hs hl hu
  have hc := clearing_bound h k m
  rw [abs_mul,abs_of_pos hc.pos]
  have H := hc.mul hs
  unfold d slope at hl hu
  unfold Encloses principalScale sampleExp at H
  push_cast at H
  unfold directDecay
  exact ⟨le_trans (exp_le_exp.mpr (by linarith only [hl])) H.1,
    H.2.trans (exp_le_exp.mpr (by linarith only [hu]))⟩

end HigherLucas
