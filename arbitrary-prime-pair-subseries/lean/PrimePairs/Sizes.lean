module

public import PrimePairs.Geometry

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset

def level (j : ℕ) := 1+100*j
def height (S j : ℕ) := 2^(S^level j)
def bits (S j : ℕ) := S^(level j+50)

variable {S M R n i j a b c d : ℕ}

theorem plus (hs : 2 ≤ S) (ha : a ≤ S^i) (hb : b ≤ S^j) :
    a+b ≤ S^(max i j+1) := by
  have h₁ := ha.trans (Nat.pow_le_pow_right (by omega : 0 < S) (le_max_left i j))
  have h₂ := hb.trans (Nat.pow_le_pow_right (by omega : 0 < S) (le_max_right i j))
  rw [pow_succ]
  exact (Nat.add_le_add h₁ h₂).trans (by rw [← mul_two];exact Nat.mul_le_mul_left _ hs)

theorem times (ha : a ≤ S^i) (hb : b ≤ S^j) : a*b ≤ S^(i+j) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

theorem unit (h : a ≤ S) : a ≤ S^1 := by simpa

theorem needed_size (hs : 2 ≤ S) (hm : M ≤ S) (hn : n ≤ S) :
    needed S M (S^36*n) ≤ S^78 := by
  have hp := times (le_refl (S^36)) (unit hn)
  have hx := plus hs (plus hs (unit (le_refl S)) (unit (show 1 ≤ S by omega))) hp
  have hy := plus hs hp (unit hm)
  unfold needed
  rw [sq]
  exact plus hs (plus hs (unit hm) (times hx hx)) (times hx hy)

theorem choose_size (hs : 2 ≤ S) (ha : a ≤ S^32) (hb : b ≤ S) (hm : 2*M ≤ S) :
    a+b*(2*M) ≤ S^36 :=
  (plus hs ha (times (unit hb) (unit hm))).trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem bad_size (hs : 2 ≤ S) (hn : n ≤ S) (hb : b ≤ S) (hr : 4*R ≤ S)
    (ha : a ≤ S^36*n + b*(4*R)) : a ≤ S^38 :=
  ha.trans (plus hs (times (le_refl _) (unit hn)) (times (unit hb) (unit hr)))

theorem height_low (hs : 2 ≤ S) (j : ℕ) : 2^S ≤ height S j := by
  exact Nat.pow_le_pow_right (by decide) (by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < S)
      (show 1 ≤ level j by unfold level;omega)))

theorem height_limits (hs : 2 ≤ S) (j : ℕ) :
    height S j ≤ 2^bits S j ∧ (2^bits S j)^2 ≤ height S (j+1) := by
  have hp : 0 < S := by omega
  constructor
  · exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right hp (by omega))
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left _ hs).trans (by
    unfold bits
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hp (by unfold level;omega))

theorem half (hs : 2 ≤ S) (j : ℕ) (ha : Room S (level j+49) a) : a ≤ 2^bits S j / 2 := by
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    (ha.mul (show Room S (level j+49) 2 from (Room.small hs).mono hs (by omega)) hs
      |>.mono hs (show _ ≤ level j+50 by omega))

theorem sample_size (hs : 2 ≤ S) (ha : Room S 32 a) (hb : b ≤ S) (hm : 2*M ≤ S)
    (hc : c ≤ S^38) (j : ℕ) :
    a * height S j ^ (b*(2*M)+c) ≤ 2^bits S j / 2 := by
  have ht := plus hs (times (unit hb) (unit hm)) hc
  have hy : Room S (level j) (height S j) := le_rfl
  exact half hs j ((ha.mul (hy.power ht) hs).mono hs (by omega))

end PrimePairs
