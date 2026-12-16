module

public import LambertDigits.Ramp

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset

namespace Digits

def width : ℕ := 16384
def lastBand : ℕ := 465
def radix : ℕ := 2^64

def score (upper : Bool) (z : ℕ) : ℕ :=
  if upper then width - z % width
  else z % width + if z % width < width-lastBand then width else 0

theorem score_period (u : Bool) : periodic width (score u) := by
  intro i
  simp [score,Nat.add_mod_right]

theorem score_bound (u : Bool) (i : ℕ) : score u i ≤ 2*width := by
  have := Nat.mod_lt i (show 0 < width by decide)
  unfold score
  split_ifs <;> omega

def start (u : Bool) : ℕ :=
  if u then width * ones radix 14 width - ramp radix 14 width
  else ramp radix 14 width +
    width * ones radix 14 (width-lastBand) * radix^lastBand

theorem score_pack (u : Bool) : pack radix width (score u) = start u := by
  let f := fun i : ℕ => if i < width-lastBand then width else 0
  have ht : pack radix width f =
      width * ones radix 14 (width-lastBand) * radix^lastBand := by
    have hw : lastBand ≤ width := by decide
    conv => lhs; arg 2; rw [← Nat.sub_add_cancel hw]
    rw [pack_concat]
    have he : pack radix (width-lastBand) f =
        pack radix (width-lastBand) (fun _ => width) :=
      pack_congr fun i hi => ite_eq_left hi
    have hz : (fun i => f (width-lastBand+i)) = fun _ => 0 :=
      funext fun i => ite_eq_right (by omega)
    rw [he,hz,pack_const radix 14 _ _ (by decide)]
    simp [pack]
  cases u with
  | false =>
    have e : pack radix width (score false) = pack radix width (fun i => i+f i) := by
      apply pack_congr
      intro i hi
      simp [score,Nat.mod_eq_of_lt hi,f]
    rw [e,pack_add,ramp_eq radix 14 width (by decide),ht]
    rfl
  | true =>
    have e : pack radix width (fun i => score true i + i) =
        pack radix width (fun _ => width) := by
      apply pack_congr
      intro i hi
      simp [score,Nat.mod_eq_of_lt hi,Nat.sub_add_cancel hi.le]
    rw [pack_add,ramp_eq radix 14 width (by decide),pack_const radix 14 _ _ (by decide)] at e
    exact Nat.eq_sub_of_add_eq e

def fold (v : ℕ) : ℕ := (v &&& (2^1048576-1)) + (v >>> 1048576)

set_option exponentiation.threshold 1048576 in
theorem fold_mod (v : ℕ) : fold v ≡ v [MOD cycleSize radix width] := by
  rw [fold,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  have he : radix^width = 2^1048576 := by rw [radix,← pow_mul];exact congrArg (fun i : ℕ => (2:ℕ)^i) (show 64*width=1048576 by decide)
  rw [cycleSize,he]
  have hn : 0 < 2^1048576 := pow_pos (by decide) _
  suffices ∀ n : ℕ, 0 < n → v % n + v / n ≡ v [MOD n-1] from this _ hn
  clear he hn
  intro n hn
  have h : 1 ≡ n [MOD n-1] := by
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_sub_one, add_comm n 1]
      exact (Nat.add_mod_right 1 n).symm
  have hh := (h.mul_right (v/n)).add_left (v%n)
  rwa [one_mul,Nat.mod_add_div] at hh

end Digits
end LambertDigits
