module

public import PrimePairs.Shells

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

variable {K H B : ℕ}

theorem scale_big (_h : 2 ≤ K) : 2^K ≤ scale K :=
  Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)

theorem powers (h : 1 ≤ K) {i j : ℕ} (hl : i ≤ j) : K^i ≤ K^j :=
  Nat.pow_le_pow_right h hl

theorem width (hk : 256 ≤ K) (hh : H+1 ≤ 2^K) (hb : B = (H+1)^(K*K)) :
    B ≤ scale K ∧ Fintype.card (First K K) ≤ scale K ∧
    Fintype.card (Second K K B) ≤ scale K ∧
    Fintype.card (First K K × Second K K B) ≤ scale K ∧
    Fintype.card (Network.Pos (First K K) (Second K K B) K H) ≤ scale K := by
  have hp : 1 ≤ K := by omega
  have ht : B ≤ 2^(K^3) := by
    rw [hb,show K^3=K*(K*K) by ring,pow_mul 2 _ _]
    exact Nat.pow_le_pow_left hh _
  have hb' : 4*B ≤ 2^(2*K^3) := by
    have he : 2 ≤ K^3 := by have := Nat.le_self_pow (by decide : 3 ≠ 0) K;omega
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul (by exact Nat.pow_le_pow_right (by decide : 0 < 2) he) ht
  have ha : Fintype.card (First K K) ≤ 2^(K^2) := by
    simp [First,Rows,Pos,sq]
  have hd : Fintype.card (Second K K B) ≤ 2^(2*K^5) := by
    rw [show 2*K^5=2*K^3*(K*K) by ring,pow_mul 2 _ _]
    simpa [Second,Rows,Pos] using Nat.pow_le_pow_left hb' (K*K)
  have hu : K^2+2*K^5+K ≤ K^7 := by
    have hm := Nat.mul_le_mul_left (K^5) (show 4 ≤ K by omega)
    rw [← pow_succ] at hm
    change K^5*4 ≤ K^6 at hm
    have hl := Nat.le_self_pow (by decide : 5 ≠ 0) K
    have := powers hp (by decide : 2 ≤ 5)
    have := powers hp (by decide : 6 ≤ 7)
    omega
  have hd' := Nat.mul_le_mul ha hd
  rw [← pow_add] at hd'
  have hv := Nat.mul_le_mul hd' (show H-K ≤ 2^K by omega)
  rw [← pow_add] at hv
  simp only [Network.Pos,Fintype.card_prod,Fintype.card_fin]
  exact ⟨ht.trans (Nat.pow_le_pow_right (by decide) (powers hp (by decide))),
    ha.trans (Nat.pow_le_pow_right (by decide) (by omega : K^2 ≤ K^7)),
    hd.trans (Nat.pow_le_pow_right (by decide) (by omega : 2*K^5 ≤ K^7)),
    hd'.trans (Nat.pow_le_pow_right (by decide) (by omega : K^2+2*K^5 ≤ K^7)),
    hv.trans (Nat.pow_le_pow_right (by decide) hu)⟩

theorem bits_bound (hk : 256 ≤ K) (j : ℕ) (hj : j < K^2) :
    2*(scale K*(2*(bits (scale K) j+2))) ≤ 2^(K^12) := by
  have hs : 2 ≤ scale K := (show 2 ≤ 2^K by
    have := Nat.lt_two_pow_self (n:=K);omega).trans (scale_big (by omega))
  have h2 := unit hs
  have he := times h2 (times (unit (le_refl (scale K))) (times h2
    (plus hs (le_refl ((scale K)^(level j+50))) h2)))
  refine he.trans ?_
  unfold scale
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hv : 1+(1+(1+(max (level j+50) 1+1))) ≤ K^3 := by
    have ht := Nat.mul_le_mul_left (K^2) hk
    rw [← pow_succ] at ht
    change K^2*256 ≤ K^3 at ht
    unfold level
    omega
  exact (Nat.mul_le_mul_left _ hv).trans (by
    rw [← pow_add]
    exact powers (by omega) (by decide))

end PrimePairs
