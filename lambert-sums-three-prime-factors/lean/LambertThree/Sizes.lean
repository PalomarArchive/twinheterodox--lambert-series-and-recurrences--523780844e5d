module

public import LambertThree.Location

@[expose] public section
noncomputable section
namespace LambertThree
open PrimePairs Finset

def bits (S j : ℕ) := S^(level j+80)
variable {S M L n i j a b c : ℕ}

theorem needed_size (hs : 65 ≤ S) (hm : M ≤ S) (hn : n ≤ S) :
    needed S M (S^54*n) ≤ S^172 := by
  have h : 2 ≤ S := by omega
  have hp := times (le_refl (S^54)) (unit hn)
  have hx := plus h (plus h (unit (le_refl S)) (unit (show 1 ≤ S by omega))) hp
  have h1 := plus h (unit hm) (times hx (unit hs))
  have h2 := plus h (unit hm) (times hx h1)
  exact plus h (unit hm) (times hx h2)

theorem choose_size (hs : 2 ≤ S) (ha : a ≤ S^50) (hb : b ≤ S) (hm : 3*M ≤ S) :
    a+b*(3*M) ≤ S^54 :=
  (plus hs ha (times (unit hb) (unit hm))).trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem bad_size (hs : 2 ≤ S) (hn : n ≤ S) (hb : b ≤ S) (hr : 165888*L ≤ S)
    (ha : a ≤ S^54*n + b*(165888*L)) : a ≤ S^56 :=
  ha.trans (plus hs (times (le_refl _) (unit hn)) (times (unit hb) (unit hr)))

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

theorem half (hs : 2 ≤ S) (j : ℕ) (ha : Room S (level j+79) a) : a ≤ 2^bits S j / 2 := by
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    (ha.mul (show Room S (level j+79) 2 from (Room.small hs).mono hs (by omega)) hs
      |>.mono hs (show _ ≤ level j+80 by omega))

theorem sample_size (hS : 8 ≤ S) (ha : Room S 50 a) (hb : b ≤ S) (hm : 3*M ≤ S)
    (hc : c ≤ S^56) (j : ℕ) :
    a * (height S j ^ 3) ^ (b*(3*M)+c) ≤ 2^bits S j / 2 := by
  have hs : 2 ≤ S := by omega
  have ht := plus hs (times (unit hb) (unit hm)) hc
  have hy : Room S (level j) (height S j) := le_rfl
  exact half hs j ((ha.mul ((hy.power (unit (show 3 ≤ S by omega))).power ht) hs).mono hs (by omega))

end LambertThree
