module

public import FormPrimes.Power.RowPoly

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open Modular UnitsPower Real
namespace RowPoly

variable {D n d p W r : ℕ} (Y : RowPoly D)

def roots (p : ℕ) : Finset (ZMod p) :=
  if _h : NeZero p then fiber D (Y.target p).choose else ∅

theorem roots_unit (p : ℕ) (a : ZMod p) (h : a ∈ Y.roots p) : IsUnit a := by
  unfold roots at h
  split at h
  · exact (mem_filter.mp h).2.1
  simp at h

theorem roots_card (hD : 0 < D) (hp : p.Prime) : (Y.roots p).card ≤ 2*D := by
  have hi : NeZero p := ⟨hp.ne_zero⟩
  rw [roots,dite_eq_left hi]
  refine (UnitsPower.size hD _).trans ?_
  have he : p.primeFactors = {p} := by
    ext q
    rw [mem_singleton]
    exact ⟨fun h => (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors h) hp).mp
      (Nat.dvd_of_mem_primeFactors h),fun h => h.symm ▸ hp.mem_primeFactors_self⟩
  simp [he]

theorem root (hp : p.Prime) (hn : n.Coprime p) (hd : p ∣ Y.trimmed n) :
    (n:ZMod p) ∈ Y.roots p := by
  have hi : NeZero p := ⟨hp.ne_zero⟩
  rw [roots,dite_eq_left hi]
  exact mem_filter.mpr ⟨mem_univ _,(ZMod.isUnit_iff_coprime _ _).mpr hn,
    (Y.target p).choose_spec _ hd⟩

theorem unit_test [NeZero d] (hD : 0 < D) (hn : n.Coprime Y.constant.natAbs) :
    mark (d ∣ Y.trimmed n) ≤ mark ((n:ZMod d) ∈ fiber D (Y.target d).choose) := by
  refine mark_le fun h => mem_filter.mpr ⟨mem_univ _,?_,(Y.target _).choose_spec _ h⟩
  exact (ZMod.isUnit_iff_coprime _ _).mpr ((Y.unit_value hD hn).of_dvd_right
    (h.trans (Y.trim_dvd n)))

def tally (W n : ℕ) := (smallDivisors (Y.trimmed n) W).card

theorem count (hW : 2 ≤ W) (hn : Y.value n ≠ 0) (hu : (Y.value n).natAbs ≤ W^r) :
    (Y.value n).natAbs.divisors.card ≤ Y.content.divisors.card*(2+Y.tally W n)^r := by
  have hc := count_chunks hW (Y.trim_pos hn) ((Nat.div_le_self _ _).trans hu :
    Y.trimmed n ≤ W^r)
  exact le_trans (by rw [← Y.factor n]; exact Sieve.count_mul Y.content (Y.trimmed n))
    (Nat.mul_le_mul_left Y.content.divisors.card hc)

theorem compare {U : Finset ℕ} (h : ∀ p : ℕ, p.Prime → p ≤ W^2 → p ∣ Y.trimmed n → p ∈ U) :
    (Y.tally W n:ℝ) ≤ ∑ d ∈ Sieve.short (W^2) U, mark (d ∣ Y.trimmed n) := by
  rw [count_mark]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro d hd
  obtain ⟨hd',hl⟩ := mem_filter.mp hd
  have ht := (Nat.mem_divisors.mp hd').1
  have hp := Nat.pos_of_mem_divisors hd'
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hl⟩,?_⟩,ht⟩
  intro p hh
  exact h p (Nat.prime_of_mem_primeFactors hh)
    ((Nat.le_of_dvd hp (Nat.dvd_of_mem_primeFactors hh)).trans hl)
    ((Nat.dvd_of_mem_primeFactors hh).trans ht)

end RowPoly

end PowerClasses
