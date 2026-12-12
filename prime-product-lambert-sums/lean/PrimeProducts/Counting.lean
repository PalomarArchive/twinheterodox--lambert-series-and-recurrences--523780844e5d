module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

open scoped Classical

def layer (j m : ℕ) : Prop := Squarefree m ∧ m.primeFactors.card = j

def products (b j : ℕ) : ℝ :=
  ∑' m : ℕ, if layer j m then 1/((b:ℝ)^m - 1) else 0

theorem coefficient (n j : ℕ) (hn : n ≠ 0) :
    (n.divisors.filter (layer j)).card = n.primeFactors.card.choose j := by
  rw [← card_powersetCard]
  have hf : ∀ S ∈ n.primeFactors.powersetCard j, (∏ p ∈ S, p).primeFactors = S :=
    fun _ h => Nat.primeFactors_prod fun _ hp =>
      Nat.prime_of_mem_primeFactors ((mem_powersetCard.mp h).1 hp)
  refine card_bij' (fun m _ => m.primeFactors) (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hd,_,hc⟩ := mem_filter.mp hm
    exact mem_powersetCard.mpr ⟨Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hn,hc⟩
  · intro S hs
    obtain ⟨h,c⟩ := mem_powersetCard.mp hs
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hn⟩,?_,by rw [hf S hs,c]⟩
    · exact (prod_dvd_prod_of_subset _ _ _ h).trans (Nat.prod_primeFactors_dvd _)
    have he := Nat.squarefree_prod_primeFactors (∏ p ∈ S, p)
    rwa [hf S hs] at he
  · exact fun _ hm => Nat.prod_primeFactors_of_squarefree (mem_filter.mp hm).2.1
  exact hf

theorem layer_prime (m : ℕ) : layer 1 m ↔ Nat.Prime m := by
  constructor
  · rintro ⟨hs,hc⟩
    obtain ⟨p,hp⟩ := card_eq_one.mp hc
    have h : Nat.Prime p := Nat.prime_of_mem_primeFactors (by rw [hp];simp : p ∈ m.primeFactors)
    have he := Nat.prod_primeFactors_of_squarefree hs
    rw [hp,prod_singleton] at he
    exact he ▸ h
  exact fun h => ⟨h.squarefree,by rw [h.primeFactors,card_singleton]⟩

end PrimeProducts
