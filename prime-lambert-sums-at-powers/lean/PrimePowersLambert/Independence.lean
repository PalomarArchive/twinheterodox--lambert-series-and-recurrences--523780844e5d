module

public import PrimePowersLambert.Powers
public import SparseLambert.Relations

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

open scoped Classical

theorem independent (F : ℕ → (ℕ → ℤ) → ℝ) (I : Finset ℕ) (P : ℕ → Set ℕ)
    (q : ℕ → ℚ) (r : ℚ)
    (hp : ∀ j ∈ I, (P j).Infinite ∧ ∀ p ∈ P j, Nat.Prime p)
    (hF : ∀ j ∈ I, ∀ z : ℤ, F j (fun p => z * choosePrimes (P j) p) =
      (z:ℝ) * F j (choosePrimes (P j)))
    (hcrit : ∀ (a : ℕ → ℕ → ℤ) (J : ℝ), (∀ j ∈ I, ∀ p, Nat.Prime p → |(a j p:ℝ)| ≤ J) →
      (∃ s : ℚ, ∑ j ∈ I, F j (a j) = s) → stops I a)
    (h : (r:ℝ) + ∑ j ∈ I, (q j:ℝ) * F j (choosePrimes (P j)) = 0) :
    r = 0 ∧ ∀ j ∈ I, q j = 0 := by
  obtain ⟨D,hD,z,hz⟩ := SparseLambert.denominators (I.sup id + 1) q
  have he : ∀ j ∈ I, (z j:ℚ) = D*q j := fun j hj =>
    hz j (mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj)))
  let a := fun j p => z j * choosePrimes (P j) p
  have hw : ∀ j ∈ I, ∀ p, Nat.Prime p → |(a j p:ℝ)| ≤ ∑ i ∈ I, |(z i:ℝ)| := by
    intro j hj p _
    apply le_trans _ (single_le_sum (f := fun i => |(z i:ℝ)|) (fun _ _ => abs_nonneg _) hj)
    unfold a choosePrimes
    split <;> simp
  have hs : ∑ j ∈ I, F j (a j) = ((D * -r : ℚ):ℝ) := by
    push_cast
    rw [← eq_neg_of_add_eq_zero_right h,mul_sum]
    apply sum_congr rfl
    intro j hj
    have hv := congrArg (fun x : ℚ => (x:ℝ)) (he j hj)
    push_cast at hv
    rw [show F j (a j) = _ from hF j hj (z j),hv,mul_assoc]
  obtain ⟨N,hN⟩ := hcrit a _ hw ⟨_,hs⟩
  have hq : ∀ j ∈ I, q j = 0 := by
    intro j hj
    obtain ⟨p,hp',hn⟩ := (hp j hj).1.exists_gt N
    have hv : z j = 0 := by
      simpa [a,choosePrimes,hp'] using hN p hn ((hp j hj).2 p hp') j hj
    have hh := he j hj
    rw [hv,Int.cast_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (by exact_mod_cast hD)
  refine ⟨?_,hq⟩
  rw [sum_eq_zero (fun j hj => by rw [hq j hj,Rat.cast_zero,zero_mul]),add_zero] at h
  exact_mod_cast h

theorem independent_powers (b : ℕ) (I : Finset ℕ) (P : ℕ → Set ℕ)
    (q : ℕ → ℚ) (r : ℚ) (hb : 2 ≤ b) (hI : ∀ j ∈ I, 0 < j)
    (hp : ∀ j ∈ I, (P j).Infinite ∧ ∀ p ∈ P j, Nat.Prime p)
    (h : (r:ℝ) + ∑ j ∈ I, (q j:ℝ) * atPower b j (choosePrimes (P j)) = 0) :
    r = 0 ∧ ∀ j ∈ I, q j = 0 := by
  apply independent (atPower b) I P q r hp _ _ h
  · intro j _ z
    rw [atPower,atPower,← tsum_mul_left]
    apply tsum_congr
    intro p
    by_cases hv : p.Prime <;> simp [primePart,hv,mul_div_assoc]
  intro a J hw
  exact (rational_powers b I a J hb hI hw).mp

end PrimePowersLambert
