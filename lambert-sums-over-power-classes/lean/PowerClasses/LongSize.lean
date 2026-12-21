module

public import PowerClasses.Extent

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular.Data
open Real Filter
variable {a : ℕ → ℤ} {b r : ℕ} {d : Data a b r} {Z x : ℝ} {n : ℕ}

theorem long_length (hx : 32 ≤ x) (hg : (extent Z:ℝ)^20 ≤ x) :
    Upper x ((extended Z x).len:ℝ) 3 := by
  have hu : 1 ≤ x := by linarith
  have hm (i : ℕ) (hi : i ≤ 20) : (extent Z:ℝ)^i ≤ x := by
    rcases le_total 1 (extent Z:ℝ) with h|h
    · exact (pow_le_pow_right₀ h hi).trans hg
    · exact (pow_le_one₀ (by positivity) h).trans hu
  change Upper x (↑((extent Z)^4*((extent Z)^8+4*⌊x⌋₊):ℕ)) 3
  push_cast
  have hj : Upper x ((extent Z:ℝ)^4) 1 := ⟨by positivity,by rw [pow_one];exact hm _ (by decide)⟩
  have hq : Upper x ((extent Z:ℝ)^8+4*⌊x⌋₊) 2 := ⟨by positivity,
    by nlinarith [hm 8 (by decide),Nat.floor_le (by linarith : 0 ≤ x)]⟩
  exact hj.mul hq

theorem extended_start (d : Data a b r) :
    ∀ᶠ Z in atTop, (extended Z (yard Z (r*b))).Range d (yard Z (r*b)) := by
  have hn : 0 < r*b := by have := d.n_large;omega
  filter_upwards [extent_big.eventually d.ready,eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 40000),extent_small hn,
    ceiling_yard hn,(yard_big hn).eventually (eventually_ge_atTop 32)]
    with Z h hz ht hg hh hx
  let x := yard Z (r*b)
  have h32 : 32 ≤ x := hx
  have h1 : 1 ≤ x := by linarith
  have hp : 0 < x := by linarith
  have hz0 : 0 < Z := by linarith
  have he : x^(10000000*(r*b)) = Z := yard_size hz0 hn
  have hZ : x ≤ Z := ((Upper.unit hp.le).le h1 (j:=10000000*(r*b)) (by omega)).trans_eq he
  have hl : log Z ≤ x := le_trans (b:=16*log Z) (by linarith) ((Nat.le_ceil _).trans hh)
  refine ⟨h,hz,ht,rfl,by linarith,hg,hh,Nat.floor_le hp.le,?_,le_rfl,?_,?_,?_,
    long_cost d.n_large hx rfl hz0,(price_bound d.n_large hx rfl).1,extent_room hz⟩
  · change Z ≤ x^2*(Z/(8*x))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show 8 ≤ x by linarith) (by positivity : 0 ≤ x*Z)]
  · change 1 ≤ log Z/2;linarith
  · have hj : 1 ≤ (extent Z:ℝ) := by
      exact_mod_cast (by have := h.large;omega : 1 ≤ extent Z)
    apply Nat.cast_le (α:=ℝ) |>.mp
    change (↑((extent Z)^12:ℕ):ℝ) ≤ (⌈Z⌉₊:ℝ)
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ hj (by decide : 12 ≤ 20)).trans
      (hg.trans (hZ.trans (Nat.le_ceil _)))
  · change 4*((extended Z x).len:ℝ)*log Z ≤ (⌈Z⌉₊:ℝ)^2*1
    have h4 : Upper x 4 1 := ⟨by norm_num,by rw [pow_one];linarith⟩
    have ht' : Upper x (log Z) 1 := ⟨by linarith,by rwa [pow_one]⟩
    have hc := ((h4.mul (long_length h32 hg)).mul ht').le h1 (j:=10000000*(r*b)) (by omega)
    rw [mul_one]
    exact (hc.trans_eq he).trans ((Nat.le_ceil _).trans
      (le_self_pow₀ (le_trans (by linarith : 1 ≤ Z) (Nat.le_ceil _)) (by decide)))
end Modular.Data
end PowerClasses
