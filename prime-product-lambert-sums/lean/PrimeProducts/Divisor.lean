module

public import PrimeProducts.Cancellation

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

def outside (W n : ℕ) := n.primeFactors.filter fun p => ¬p ∣ W

def small (N W n : ℕ) := (range N).filter fun i => (i+1).Coprime W ∧ i+1 ∣ n

theorem small_cover (N W n : ℕ) (hn : 0 < n) (hs : n ≤ N^2) :
    2^(outside W n).card ≤ 2 * (small N W n).card := by
  let S := outside W n
  let P := fun A : Finset ℕ => ∏ p ∈ A, p
  have sub : S ⊆ n.primeFactors := filter_subset ..
  have hp : ∀ p ∈ S, Nat.Prime p := fun p h => Nat.prime_of_mem_primeFactors (sub h)
  have hd : ∀ A ⊆ S, P A ∣ n := fun A h =>
    (prod_dvd_prod_of_subset _ _ _ (h.trans sub)).trans (Nat.prod_primeFactors_dvd n)
  have hf : ∀ A ⊆ S, (P A).primeFactors = A := fun A h =>
    Nat.primeFactors_prod (fun p h' => hp p (h h'))
  let L := S.powerset.filter fun A => P A ≤ N
  have h₁ : L.card ≤ (small N W n).card := by
    apply card_le_card_of_injOn fun A => P A - 1
    · intro A ha
      obtain ⟨ha',hle⟩ := mem_filter.mp ha
      have h := mem_powerset.mp ha'
      have hv := Nat.pos_of_dvd_of_pos (hd A h) hn
      refine mem_filter.mpr ⟨mem_range.mpr (by dsimp only; omega),?_⟩
      rw [Nat.sub_add_cancel hv]
      exact ⟨Nat.coprime_prod_left_iff.mpr fun p h' =>
        (hp p (h h')).coprime_iff_not_dvd.mpr (mem_filter.mp (h h')).2,hd _ h⟩
    · intro A ha B hb he
      have hx := mem_powerset.mp (mem_filter.mp ha).1
      have hy := mem_powerset.mp (mem_filter.mp hb).1
      have ha' := Nat.pos_of_dvd_of_pos (hd A hx) hn
      have hb' := Nat.pos_of_dvd_of_pos (hd B hy) hn
      have h : P A = P B := by dsimp only at he; omega
      exact (hf A hx).symm.trans ((congrArg Nat.primeFactors h).trans (hf B hy))
  have h₂ : (S.powerset.filter fun A => ¬ P A ≤ N).card ≤ L.card := by
    apply card_le_card_of_injOn fun A => S \ A
    · intro A ha
      obtain ⟨ha',hlt⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_⟩
      have hv : P (S \ A) * P A ≤ N*N := by
        unfold P
        rw [prod_sdiff (mem_powerset.mp ha'),← sq]
        exact (Nat.le_of_dvd hn (hd S (by rfl))).trans hs
      by_contra! h
      exact (not_lt.mpr hv) (Nat.mul_lt_mul_of_lt_of_lt h (lt_of_not_ge hlt))
    · intro A ha B hb he
      simpa only [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp ha).1),
        Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hb).1)] using
        congrArg (fun T => S \ T) he
  have hx := card_filter_add_card_filter_not (s := S.powerset) (fun A => P A ≤ N)
  rw [card_powerset] at hx
  change 2^S.card ≤ _
  rw [← hx,two_mul]
  exact Nat.add_le_add h₁ (h₂.trans h₁)

end PrimeProducts
