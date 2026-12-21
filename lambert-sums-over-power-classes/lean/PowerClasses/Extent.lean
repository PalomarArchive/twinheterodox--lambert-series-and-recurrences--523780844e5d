module

public import PowerClasses.PolynomialBound

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular.Data
open Real Filter
variable {a : ℕ → ℤ} {b r : ℕ} {d : Data a b r} {Z x : ℝ} {n : ℕ}

def extent (Z : ℝ) := ⌈4*(log Z)^2⌉₊
def price (Z : ℝ) := 4*(fourth Z/2+2)+24
def extended (Z x : ℝ) : Plan := ⟨extent Z,⌊x⌋₊,⌈Z⌉₊,Z,1,price Z,Z/(8*x),x⟩

theorem extent_big : Tendsto extent atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop ((k:ℝ)+1))] with Z h
  apply Nat.cast_le (α:=ℝ) |>.mp
  exact le_trans (b:=4*(log Z)^2) (by nlinarith [Nat.cast_nonneg (α:=ℝ) k]) (Nat.le_ceil _)

theorem extent_small (hn : 0 < n) :
    ∀ᶠ Z : ℝ in atTop, (extent Z:ℝ)^20 ≤ yard Z n := by
  filter_upwards [slow (searchRate_pos hn) 60,tendsto_log_atTop.eventually
    (eventually_ge_atTop 5)] with Z h ht
  rw [pace_yard,show (60:ℕ) = 3*20 by rfl,pow_mul] at h
  apply le_trans _ h
  apply pow_le_pow_left₀ (by positivity)
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*(log Z)^2)).le.trans
    (by nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (log Z))])

theorem extent_room (hz : 2 ≤ Z) : (⌈Z⌉₊:ℝ) ≤ room (extent Z) := by
  have hp : 0 < Z := by linarith
  calc
    _ ≤ Z+1 := (Nat.ceil_lt_add_one hp.le).le
    _ ≤ Z^2 := by nlinarith
    _ = exp (2*log Z) := by rw [two_mul,exp_add,exp_log hp,sq]
    _ ≤ room (extent Z) := by
      rw [room,exp_le_exp,le_sqrt (by have := log_pos (by linarith : 1 < Z);positivity)
        (by positivity)]
      exact le_trans (b:=4*(log Z)^2) (by apply le_of_eq;ring) (Nat.le_ceil _)

theorem price_bound (hn : 2 ≤ n) (hx : 32 ≤ x) (hu : x = yard Z n) :
    1 ≤ price Z ∧ Upper x (price Z) (128*n) := by
  have h2 : 2 ≤ x := by linarith
  have h1 := one_lt_two.le.trans h2
  have hf : fourth Z = x^(125*n) := by rw [hu,yard_fourth (by omega : 0 < n)]
  have hi : Upper x (fourth Z) (125*n) := ⟨by rw [hf];positivity,hf.le⟩
  have hw : Upper x 32 1 := ⟨by norm_num,by rwa [pow_one]⟩
  have he : price Z = 2 * fourth Z + 32 := by unfold price;ring
  rw [he]
  exact ⟨by linarith [hi.nn],(((Upper.num h2).mul hi).add hw h2).weaken h1 (by omega)⟩

theorem long_cost (hn : 2 ≤ n) (hx : 32 ≤ x) (hu : x = yard Z n) (hz : 0 < Z) :
    (8*price Z)^2 ≤ (⌈Z⌉₊:ℝ) := by
  have hb := (price_bound hn hx hu).2
  have h8 : Upper x 8 1 := ⟨by norm_num,by rw [pow_one];linarith⟩
  apply le_trans _ (Nat.le_ceil _)
  exact (((h8.mul hb).pow 2).le (by linarith) (j:=10000000*n) (by omega)).trans_eq
    (by rw [hu,yard_size hz (by omega : 0 < n)])
end Modular.Data
end PowerClasses
