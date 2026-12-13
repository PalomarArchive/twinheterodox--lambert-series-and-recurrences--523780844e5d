module

public import PrimePairs.Test

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset

/-- A bound on the binary length, measured in powers of S. -/
def Room (S n x : ℕ) := x ≤ 2^(S^n)

namespace Room
variable {S n m x y : ℕ} {ι : Type}

theorem mono (h : Room S n x) (hs : 2 ≤ S) (hle : n ≤ m) : Room S m x :=
  le_trans h (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_right (by omega) hle))

theorem down (h : Room S n x) (hle : y ≤ x) : Room S n y := hle.trans h

theorem small (h : x ≤ S) : Room S 1 x := by
  unfold Room
  rw [pow_one]
  exact h.trans Nat.lt_two_pow_self.le

theorem one (S n : ℕ) : Room S n 1 := Nat.one_le_pow _ _ (by decide)

theorem mul (h : Room S n x) (g : Room S m y) (hs : 2 ≤ S) :
    Room S (max n m + 1) (x*y) := by
  refine (Nat.mul_le_mul (h.mono hs (le_max_left n m)) (g.mono hs (le_max_right n m))).trans ?_
  rw [← pow_add,pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by rw [← mul_two];exact Nat.mul_le_mul_left _ hs)

theorem add (h : Room S n x) (g : Room S m y) (hs : 2 ≤ S) :
    Room S (max n m + 1) (x+y) := by
  refine (Nat.add_le_add (h.mono hs (le_max_left n m)) (g.mono hs (le_max_right n m))).trans ?_
  rw [← mul_two,← pow_succ,pow_succ S]
  apply Nat.pow_le_pow_right (by decide)
  have hp : 0 < S^(max n m) := pow_pos (by omega) _
  exact (show S^(max n m)+1 ≤ S^(max n m)*2 by omega).trans (Nat.mul_le_mul_left _ hs)

theorem power (h : Room S n x) (hle : y ≤ S^m) :
    Room S (n+m) (x^y) := by
  refine (Nat.pow_le_pow_left h y).trans ?_
  rw [← pow_mul,pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hle)

theorem prod {f : ι → ℕ} {F : Finset ι} (h : ∀ i ∈ F, Room S n (f i))
    (hc : F.card ≤ S^m) : Room S (n+m) (∏ i ∈ F, f i) :=
  (power (le_refl _ : Room S n (2^(S^n))) hc).down (prod_le_pow_card F f _ h)

theorem gap [Fintype ι] {f : ι → ℕ} (h : ∀ i, Room S n (f i))
    (hc : Fintype.card ι ≤ S) : Room S (n+1+1) (gaps f) := by
  have hs : (univ : Finset ι).card ≤ S^1 := by simpa
  exact prod (fun i _ => prod (fun j _ => max_le (one S n)
    ((h j).down (Nat.sub_le ..))) hs) hs

theorem modulus [Fintype ι] {a : ArrayData ι} {A : ℕ} (hs : 2 ≤ S)
    (hc : Fintype.card ι ≤ S) (ha : Room S n A) (hu : ∀ i, Room S n (a.u i)) :
    Room S (n+1+1+1+1) (a.modulus A) := by
  have ht : (univ : Finset ι).card ≤ S^1 := by simpa
  refine prod (fun i _ => ?_) ht
  have hz := (one S (n+1)).add (ha.mul (hu i) hs) hs
  simp only [max_self] at hz
  exact power hz (show 2 ≤ S^1 by simpa)

end Room

end PrimePairs
