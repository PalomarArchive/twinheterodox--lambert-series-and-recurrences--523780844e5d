module

public import PrimePowersLambert.Errors

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def piece (t : ℕ × ℕ × ℤ) (A U x R : ℕ) (r : ℝ) (c : ℕ → ℕ → ℤ)
    (j k : ℕ) :=
  (t.2.2:ℝ) * retained c U R (place x U R j + shift A (t,k)) k * r^k

def layer (S : Finset (ℕ × ℕ × ℤ)) (A U x R : ℕ) (r : ℝ) (c : ℕ → ℕ → ℤ)
    (j k : ℕ) := ∑ t ∈ S, piece t A U x R r c j k

theorem small_index {g D A U x R t} (hs : Sampled g D A U x R t)
    (hx : x < U) (hr : 10 ≤ R) (j k : ℕ) (hj : j < R^16) :
    place x U R j + shift A (t,k) ≤ R^(20+k) := by
  have hu := hs.2.1
  have hq := Nat.le_of_dvd hs.1 hs.2.2.2.2.2.2.2.1
  have h₁ : place x U R j ≤ 3*R^18 := by
    have h₂ := Nat.mul_le_mul (Nat.pow_le_pow_left hu.le 2) hj.le
    have h₃ := Nat.mul_le_mul_right (R^16) (Nat.pow_le_pow_left hu.le 2)
    rw [← pow_add,show 2+16=18 by decide] at h₂ h₃
    have h₄ : R ≤ R^18 := Nat.le_self_pow (by decide) _
    unfold place
    omega
  have h₂ : shift A (t,k) ≤ k*U := by
    calc
      _ ≤ k+A*(k*t.1) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _
      _ = k*dilation A t := by unfold dilation;ring
      _ ≤ _ := Nat.mul_le_mul_left _ hq
  have h₃ : k ≤ R^k := (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left (by omega) _)
  have h₄ : 0 < R^k := pow_pos (by omega) _
  have h₅ : R ≤ R^18 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ 3*R^18*R^k+R^18*R^k := Nat.add_le_add
      (h₁.trans (Nat.le_mul_of_pos_right _ h₄))
      (h₂.trans (by rw [mul_comm k U];exact Nat.mul_le_mul (hu.le.trans h₅) h₃))
    _ = 4*R^18*R^k := by ring
    _ ≤ _ := by
      rw [pow_add,show 20=2+18 by decide,pow_add R 2 18]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2≤R) 2))

theorem layer_difference {g D A U x R S} (h : Plan g D A U x S)
    (hu : U < R) (hl : 16*g < R) (hr : 10 ≤ R) {J c} (hc : Regular D J c)
    (r : ℝ) (hr₀ : 0 < r) (k : ℕ) (hk : 4*g < k) :
    mean (R^16) (fun j => |signed S A U x R r c j k - layer S A U x R r c j k|) ≤
      (12:ℝ)^g * ((20+k)*J*r^k) := by
  have hR : 0 < R := by omega
  apply le_trans _ (mean_const (pow_pos hR 16) _).le
  apply mean_le
  intro j hj
  rw [signed,layer,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have hz : ∑ _t ∈ S, ((20+(k:ℝ))*J*r^k) = (12:ℝ)^g*((20+k)*J*r^k) := by
    rw [sum_const,nsmul_eq_mul,h.1,Nat.cast_pow];norm_num
  rw [← hz]
  apply sum_le_sum
  intro t ht
  have hs := sampled h hu hl ht
  have hm := small_index hs h.2.2.2.2.2.2.2.2.1 hr j k hj
  have hn : 0 < place x U R j + shift A (t,k) := by
    simp only [shift];omega
  rw [shifted_eq hs j k hk,piece,← sub_mul,← mul_sub,abs_mul,abs_mul,
    abs_of_pos (pow_pos hr₀ _),show |(t.2.2:ℝ)|=1 by exact_mod_cast (h.2.1 t ht).2,one_mul]
  exact mul_le_mul_of_nonneg_right (remove_large hc _ _ _ _ hn (by omega) hm) (by positivity)

end PrimePowersLambert
