module

public import LambertDigits.Bounds

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset

namespace Digits

def pack (B m : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range m, f i * B^(m-1-i)

variable {m B : ℕ} {f : ℕ → ℕ}

theorem pack_cons (B m : ℕ) (f : ℕ → ℕ) :
    pack B (m+1) f = f 0 * B^m + pack B m (fun i => f (i+1)) := by
  rw [pack,sum_range_succ',add_comm,pack]
  simp only [Nat.add_sub_cancel,Nat.sub_zero]
  congr 1
  exact sum_congr rfl fun i _ => by rw [← Nat.sub_sub, Nat.sub_right_comm]

theorem pack_last (B m : ℕ) (f : ℕ → ℕ) :
    pack B (m+1) f = B * pack B m f + f m := by
  rw [pack,sum_range_succ,pack,mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i hi
  have : i < m := mem_range.mp hi
  rw [show m-i=m-1-i+1 by omega,pow_succ]
  ring

theorem pack_bound (hB : 2 ≤ B) (hf : ∀ i, f i < B-1) (m : ℕ) :
    pack B m f < B^m := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack_last,pow_succ']
    have hh := Nat.mul_le_mul_left B ih
    rw [Nat.mul_succ] at hh
    have := hf m
    omega

theorem pack_strict (hB : 2 ≤ B) (hf : ∀ i, f i < B-1) (hm : 0 < m) :
    pack B m f < B^m-1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pack_last,pow_succ']
  have hh := Nat.mul_le_mul_left B (pack_bound hB hf n)
  rw [Nat.mul_succ] at hh
  have := hf n
  omega

def cycleSize (B m : ℕ) := B^m-1

theorem pack_shift (B r : ℕ) (hB : 2 ≤ B) (hm : 0 < m)
    (hf : ∀ i, f (i+m) = f i) :
    pack B m (fun i => f (i+r)) ≡ B^r * pack B m f [MOD cycleSize B m] := by
  induction r with
  | zero => simp; rfl
  | succ r ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have h : (B^(n+1)) ≡ 1 [MOD cycleSize B (n+1)] := by
      have hpos : 0 < B^(n+1) := pow_pos (by omega) _
      change B^(n+1) % (B^(n+1)-1) = 1 % (B^(n+1)-1)
      conv => lhs; lhs; rw [show B^(n+1) = 1+(B^(n+1)-1) by omega]
      rw [Nat.add_mod_right]
    rw [pow_succ',mul_assoc]
    refine Nat.ModEq.trans ?_ (ih.mul_left B)
    let g := fun i => f (i+r)
    have hg : g (n+1) = g 0 := by simp [g,add_comm _ r,hf]
    have he : (fun i => f (i+r.succ)) = fun i => g (i+1) :=
      funext fun i => by simp only [g];rw [show i+r.succ = i+1+r by omega]
    rw [he,pack_last,hg]
    change _ ≡ B * pack B (n+1) g [MOD _]
    rw [pack_cons B n g,mul_add, mul_left_comm B (g 0),← pow_succ',add_comm]
    simpa only [mul_one] using (h.symm.mul_left (g 0)).add_right
      (B * pack B n (fun i => g (i+1)))

end Digits

end LambertDigits
