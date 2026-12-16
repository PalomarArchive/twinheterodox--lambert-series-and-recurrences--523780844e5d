module

public import LambertDigits.Packed

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset

namespace Digits

def spread (n : ℕ) (r f : ℕ → ℕ) (x : ℕ) : ℕ :=
  ∑ i ∈ range n, f (x+r i)

def factor (B n : ℕ) (r : ℕ → ℕ) := ∑ i ∈ range n, B^r i

def periodic (m : ℕ) (f : ℕ → ℕ) := ∀ i, f (i+m) = f i

variable {m B k : ℕ} {f : ℕ → ℕ}

theorem periodic.spread' (hf : periodic m f) (n : ℕ) (r : ℕ → ℕ) :
    periodic m (spread n r f) := by
  intro i
  exact sum_congr rfl fun j _ => by rw [add_right_comm,hf _]

theorem spread_bound (hf : ∀ i, f i ≤ k) (n : ℕ) (r : ℕ → ℕ) (x : ℕ) :
    spread n r f x ≤ n*k := by
  apply (sum_le_sum (s:=range n) (fun i _ => hf (x+r i))).trans
  simp

theorem modSum {a b : ℕ → ℕ} {D : ℕ} (n : ℕ) (h : ∀ i, a i ≡ b i [MOD D]) :
    (∑ i ∈ range n, a i) ≡ (∑ i ∈ range n, b i) [MOD D] := by
  induction n with
  | zero => simp; rfl
  | succ n ih => rw [sum_range_succ,sum_range_succ]; exact ih.add (h n)

theorem pack_spread (n : ℕ) (r : ℕ → ℕ) (hB : 2 ≤ B) (hm : 0 < m)
    (hf : periodic m f) :
    pack B m (spread n r f) ≡ factor B n r * pack B m f [MOD cycleSize B m] := by
  rw [pack,factor,sum_mul]
  simp only [spread,sum_mul]
  rw [sum_comm]
  exact modSum _ fun i => pack_shift B (r i) hB hm hf

theorem extract {v : ℕ} (hm : 0 < m) (hB : 2 ≤ B) (hf : ∀ i, f i < B-1)
    (he : pack B m f ≡ v [MOD cycleSize B m]) :
    f 0 = v % cycleSize B m / B^(m-1) := by
  rw [← show pack B m f % cycleSize B m = _ from he,cycleSize, Nat.mod_eq_of_lt (pack_strict hB hf hm)]
  cases m with
  | zero => omega
  | succ n =>
    rw [pack_cons,Nat.add_sub_cancel]
    have hh := pack_bound (f:=fun i => f (i+1)) hB (fun _ => hf _) n
    exact (Nat.div_eq_of_lt_le (by omega) (by rw [add_mul,one_mul];omega)).symm

def bitStep (k : ℕ) (f : ℕ → ℕ) := spread k (fun i => 2^i) f

def bitFactor (B k : ℕ) := factor B k (fun i => 2^i)

theorem periodic.bits (hf : periodic m f) (k j : ℕ) :
    periodic m ((bitStep k)^[j] f) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.spread' _ _

theorem pack_bits (k j : ℕ) (hB : 2 ≤ B) (hm : 0 < m) (hf : periodic m f) :
    pack B m ((bitStep k)^[j] f) ≡
    bitFactor B k ^ j * pack B m f [MOD cycleSize B m] := by
  induction j with
  | zero => rw [pow_zero,one_mul,Function.iterate_zero_apply]
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (pack_spread k _ hB hm (hf.bits k j)).trans (ih.mul_left _)

end Digits
end LambertDigits
