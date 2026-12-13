module

public import PrimePairs.Room

@[expose] public section
noncomputable section
namespace PrimePairs.Room
open Finset

variable {ι : Type} [Fintype ι] {a : ArrayData ι} {S n K H B J A : ℕ} {G U : Finset ℕ}

theorem stride (hs : 2 ≤ S) (hc : Fintype.card ι ≤ S) (hU : U.card ≤ S^2)
    (hA : Room S n A) (ht : ∀ h ∈ U, Room S n h)
    (hu : ∀ i, Room S n (a.u i)) (hp : ∀ h ∈ U, ∀ i, Room S n (a.proj h i)) :
    Room S (n+6) (a.stride U A) := by
  have hg := gap hu hc
  have ht2 : Room S n 2 := Nat.one_lt_pow (by have : 0 < S^n := pow_pos (by omega) _;omega) (by decide)
  have hl := (ht2.mul hA hs).mul hg hs
  have hr := prod (f:=fun h => h * gaps (a.proj h)) (fun h hh =>
    (ht h hh).mul (gap (hp h hh) hc) hs) hU
  exact (hl.mul hr hs).mono hs (by omega)

theorem base_size (hs : 2 ≤ S) (hg : G ⊆ pool (2^S)) (hc : G.card ≤ 1) :
    Room S 3 (base S G) := by
  have hf := ((small (le_refl S)).power (m:=1) (by simp : S ≤ S^1)).down
    (Nat.factorial_le_pow S)
  have hb : Room S 1 (bigCenter S G) := by
    rw [Room,pow_one]
    refine (prod_le_pow_card _ _ (2^S) (fun p hp =>
      mem_Iic.mp (mem_filter.mp (hg (mem_filter.mp hp).1)).1)).trans ?_
    exact (Nat.pow_le_pow_right (by positivity : 0 < 2^S)
      ((card_filter_le ..).trans hc)).trans_eq (pow_one _)
  exact hf.mul hb hs

theorem radix (hs : 8 ≤ S) (ha : Room S 9 A) (hb : B ≤ S) (hh : H ≤ S) :
    Room S 17 (Outer.radix A B H) := by
  have h := show 2 ≤ S by omega
  have u := small hb
  have v := small hh
  have h2 := small (show 2 ≤ S by omega)
  have h4 := (small (show 4 ≤ S by omega)).mul u h
  have h8 := (small hs).mul u h
  have l := (v.add (ha.mul u h) h).mul h4 h
  have r := (h4.mul (v.add (ha.mul h8 h) h) h).add
    (((h2.mul u h).mul ha h).mul h4 h) h
  exact ((h2.add h4 h).add (l.add r h) h).mono h (by decide)

theorem size_shifts (a : ArrayData ι) (A : ℕ) (hh : H ≤ S) (hc : Fintype.card ι ≤ S) :
    (nextShifts a A H).card ≤ S^2 := by
  have hi : (Icc 1 H).card ≤ S := by rw [Nat.card_Icc];omega
  rw [sq]
  exact (card_biUnion_le_card_mul _ _ _ (fun _ _ => card_image_le.trans hc)).trans
    (Nat.mul_le_mul_right _ hi)

end PrimePairs.Room
