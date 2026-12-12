module

public import PrimePowersLambert.Samples

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def shiftedIndex (A U x R j k : ℕ) (t : ℕ × ℕ × ℤ) : ℕ :=
  dilation A t * (start A U x R j t+k)

def signed (S : Finset (ℕ × ℕ × ℤ)) (A U x R : ℕ)
    (r : ℝ) (c : ℕ → ℕ → ℤ) (j k : ℕ) : ℝ :=
  ∑ t ∈ S, (t.2.2:ℝ) * free U c (shiftedIndex A U x R j k t) k * r^k

theorem affine {g D A U x R t} (h : Sampled g D A U x R t) (j k : ℕ) (hk : 0 < k) :
    (shiftedIndex A U x R j k t:ℤ) = place x U R j + (k:ℤ) + A*projection k t := by
  have he := congrArg (fun n : ℕ => (n:ℤ)) (at_sample h j).1
  simp only [Nat.cast_add,Nat.cast_mul] at he
  rw [projection,ite_eq_right hk.ne',← he,shiftedIndex]
  unfold dilation
  push_cast;ring

theorem shifted_eq {g D A U x R t} (h : Sampled g D A U x R t) (j k : ℕ) (hk : 4*g < k) :
    shiftedIndex A U x R j k t = place x U R j + shift A (t,k) := by
  have ht : t.2.1 ≤ k*t.1 := h.2.2.2.2.2.2.1.trans (Nat.mul_le_mul_right _ hk.le)
  apply Int.ofNat_inj.mp
  rw [affine h _ k (by omega), projection,ite_eq_right (by omega : k ≠ 0)]
  simp only [shift,Nat.cast_add,Nat.cast_mul,Int.natCast_sub ht,add_assoc]

theorem early_zero {g D A U x R S} (h : Plan g D A U x S)
    (hu : U < R) (hr : 16*g < R) (r : ℝ) (c : ℕ → ℕ → ℤ) (j k : ℕ)
    (hk : 0 < k) (hl : k ≤ 4*g) : signed S A U x R r c j k = 0 := by
  let f := fun y : ℤ => (free U c ((place x U R j:ℤ) + k + A*y).toNat k : ℝ)
  have he : ∀ t ∈ S, f (projection k t) = (free U c (shiftedIndex A U x R j k t) k:ℝ) := by
    intro t ht
    unfold f
    rw [← affine (sampled h hu hr ht) j k hk,Int.toNat_natCast]
  rw [signed,← sum_mul]
  have hz : (∑ t ∈ S, (t.2.2:ℝ)*free U c (shiftedIndex A U x R j k t) k) = 0 := by
    apply Eq.trans _ (h.2.2.2.1 k hk hl f)
    exact sum_congr rfl (fun t ht => by rw [he t ht])
  rw [hz,zero_mul]

theorem integral_difference {g D A U x R S} (h : Plan g D A U x S)
    (hu : U < R) (hl : 16*g < R) {J c} (hc : Regular D J c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) (hwhole : ∀ n, whole (tail r c n)) (j : ℕ) :
    ∃ z : ℤ, HasSum (fun k : ℕ => signed S A U x R r c j (k+1) -
      signed S A U x R r c 0 (k+1)) (z:ℝ) := by
  choose w hw using hwhole
  let F := fun j t k => (digit c (start A U x R j t+(k+1)):ℝ)*r^(k+1)
  have hs : ∀ j t, HasSum (F j t) (w (start A U x R j t):ℝ) := by
    intro j t
    rw [← hw]
    exact (tail_converges D r J c hc hr hr' _).hasSum
  use ∑ t ∈ S, t.2.2 * (w (start A U x R j t)-w (start A U x R 0 t))
  push_cast
  have hh := hasSum_sum (s := S) (fun t _ =>
    ((hs j t).sub (hs 0 t)).mul_left (t.2.2:ℝ))
  apply hh.congr_fun
  intro k
  unfold signed
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro t ht
  have hv := congrArg (fun z : ℤ => (z:ℝ))
    (translate_free (sampled h hu hl ht) hc j (k+1) (by omega))
  simp only [Int.cast_sub] at hv
  unfold F shiftedIndex
  simp only [← sub_mul,← mul_sub,hv,mul_assoc]

end PrimePowersLambert
