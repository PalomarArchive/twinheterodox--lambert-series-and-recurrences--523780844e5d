module

public import LambertDigits.Action

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset

namespace Digits

theorem pack_add (B m : ℕ) (f g : ℕ → ℕ) :
    pack B m (fun i => f i + g i) = pack B m f + pack B m g := by
  simp [pack,add_mul,sum_add_distrib]

theorem pack_scale (B m a : ℕ) (f : ℕ → ℕ) :
    pack B m (fun i => a * f i) = a * pack B m f := by
  simp [pack,mul_sum,mul_assoc]

theorem pack_concat (B m n : ℕ) (f : ℕ → ℕ) :
    pack B (m+n) f = pack B m f * B^n + pack B n (fun i => f (m+i)) := by
  induction n with
  | zero => simp [pack]
  | succ n ih => rw [← add_assoc,pack_last,ih,pack_last,pow_succ];ring

theorem pack_congr {B m : ℕ} {f g : ℕ → ℕ} (h : ∀ i < m, f i = g i) :
    pack B m f = pack B m g := sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

def ones (B : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | d+1, n =>
    let a := ones B d (n/2)
    let b := a*B^(n/2)+a
    if n%2=0 then b else B*b+1

def ramp (B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, n =>
    let a := ramp B d (n/2)
    let b := a*B^(n/2) + ((n/2)*ones B d (n/2)+a)
    if n%2=0 then b else B*b+(n/2+n/2)

theorem even_size (n : ℕ) : n = n/2+n/2 ∨ n = n/2+n/2+1 := by omega

theorem ones_eq (B d n : ℕ) (hn : n < 2^(d+1)) :
    pack B n (fun _ => 1) = ones B d n := by
  induction d generalizing n with
  | zero =>
    have hn' : n ≤ 1 := by norm_num at hn;omega
    interval_cases n <;> simp [ones,pack]
  | succ d ih =>
    rw [pow_succ] at hn
    have hh := ih (n/2) (by omega)
    have he := pack_concat B (n/2) (n/2) (fun _ => 1)
    rw [hh] at he
    simp only [ones]
    split
    · exact (congrArg (fun x => pack B x (fun _ => 1)) (show n=n/2+n/2 by omega)).trans he
    · rw [show pack B n (fun _ => 1) = pack B (n/2+n/2+1) (fun _ => 1) by
            congr 1; omega, pack_last,he]

theorem pack_const (B d n a : ℕ) (hn : n < 2^(d+1)) :
    pack B n (fun _ => a) = a * ones B d n := by
  simpa only [mul_one,ones_eq B d n hn] using pack_scale B n a (fun _ => 1)

theorem ramp_eq (B d n : ℕ) (hn : n < 2^(d+1)) :
    pack B n (fun i => i) = ramp B d n := by
  induction d generalizing n with
  | zero =>
    have hn' : n ≤ 1 := by norm_num at hn;omega
    interval_cases n <;> simp [ramp,pack]
  | succ d ih =>
    rw [pow_succ] at hn
    have hl : n/2 < 2^(d+1) := by omega
    have he := pack_concat B (n/2) (n/2) (fun i => i)
    rw [pack_add B (n/2) (fun _ => n/2) (fun i => i),pack_const B d _ _ hl, ih _ hl] at he
    simp only [ramp]
    split
    · exact (congrArg (fun x => pack B x (fun i => i)) (show n=n/2+n/2 by omega)).trans he
    · rw [show pack B n (fun i => i) = pack B (n/2+n/2+1) (fun i => i) by
            congr 1; omega, pack_last,he]

end Digits
end LambertDigits
