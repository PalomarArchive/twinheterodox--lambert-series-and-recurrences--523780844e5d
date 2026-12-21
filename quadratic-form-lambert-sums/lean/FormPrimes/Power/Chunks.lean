module

public import FormPrimes.Power.Decay

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset Sieve
open scoped Classical

variable {n W r d k : ℕ}

def smallDivisors (n W : ℕ) := n.divisors.filter fun d => d ≤ W^2

/-- A least divisor reaching W is either a prime or a product of
two proper divisors, each below W. -/
theorem chunk (hW : 2 ≤ W) (hn : W ≤ n) :
    ∃ d : ℕ, d ∣ n ∧ W ≤ d ∧ (d.Prime ∨ d ≤ W^2) := by
  let S := n.divisors.filter fun d => W ≤ d
  have hs : S.Nonempty := ⟨n,mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩,hn⟩⟩
  let d := S.min' hs
  obtain ⟨hh,hd⟩ := mem_filter.mp (S.min'_mem hs)
  change W ≤ d at hd
  have hv : d ∣ n := (Nat.mem_divisors.mp hh).1
  refine ⟨d,hv,hd,?_⟩
  have small (q : ℕ) (hq : q ∣ d) (hlt : q < d) : q < W :=
    lt_of_not_ge fun he => hlt.not_ge (S.min'_le q
      (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hq.trans hv,by omega⟩,he⟩))
  by_cases hp : d.Prime
  · exact Or.inl hp
  right
  rw [Nat.prime_def_lt'] at hp
  push Not at hp
  obtain ⟨q,hq,hl,hdiv⟩ := hp (hW.trans hd)
  obtain ⟨k,hk⟩ := hdiv
  have hkp : 0 < k := Nat.pos_of_mul_pos_left (show 0 < q*k by rw [← hk];omega)
  have hkl : k < d := hk.symm ▸ lt_mul_of_one_lt_left hkp (by omega : 1 < q)
  have h1 := small q ⟨k,hk⟩ hl
  have h2 := small k ⟨q,by rw [hk,mul_comm]⟩ hkl
  rw [hk,sq]
  exact Nat.mul_le_mul h1.le h2.le

theorem count_small (hn : 0 < n) (hd : d ∣ n) (hw : d ≤ W^2) :
    d.divisors.card ≤ (smallDivisors n W).card := by
  refine card_le_card fun x hx => mem_filter.mpr
    ⟨Nat.divisors_subset_of_dvd hn.ne' hd hx,?_⟩
  exact (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd hn) (Nat.mem_divisors.mp hx).1).trans hw

/-- A first moment for unweighted small divisors suffices to control
the number of all divisors, including repeated prime factors. -/
theorem count_chunks (hW : 2 ≤ W) (hn : 0 < n) (hu : n ≤ W^r) :
    n.divisors.card ≤ (2+(smallDivisors n W).card)^r := by
  induction r generalizing n with
  | zero =>
    rw [pow_zero] at hu
    exact (Nat.card_divisors_le_self _).trans hu
  | succ r ih =>
    by_cases hh : n < W
    · refine le_trans (count_small hn (dvd_refl _) (hh.le.trans
        (le_self_pow₀ (by omega : 1 ≤ W) (by decide : 2 ≠ 0)))) ?_
      exact (Nat.le_add_left ..).trans (le_self_pow₀ (by omega) (by omega))
    obtain ⟨d,hd,h1,h2⟩ := chunk hW (le_of_not_gt hh)
    have he : d.divisors.card ≤ 2+(smallDivisors n W).card := by
      rcases h2 with hp|hl
      · rw [hp.divisors]
        exact (card_insert_le ..).trans (by simp)
      exact (count_small hn hd hl).trans (Nat.le_add_left ..)
    obtain ⟨k,rfl⟩ := hd
    have hk := Nat.pos_of_mul_pos_left hn
    rw [pow_succ'] at hu ⊢
    have hu' := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right k h1).trans hu) (by omega)
    refine (count_mul ..).trans (Nat.mul_le_mul he ((ih hk hu').trans ?_))
    apply Nat.pow_le_pow_left
    apply Nat.add_le_add_left
    exact card_le_card (filter_subset_filter _ (Nat.divisors_subset_of_dvd hn.ne'
      (dvd_mul_left ..)))

end PowerClasses
