module

public import FormPrimes.Power.Kernel

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open Real Sieve

namespace UnitsPower
variable {n D : ℕ}

def fiber (D : ℕ) (a : ZMod n) [NeZero n] :=
  univ.filter fun x : ZMod n => IsUnit x ∧ x^D = a

theorem size [NeZero n] (hD : 0 < D) (a : ZMod n) :
    (fiber D a).card ≤ (2*D)^n.primeFactors.card := by
  by_cases h : (fiber D a).Nonempty
  · obtain ⟨x,hx⟩ := h
    let R := fiber D a
    let v : R → (ZMod n)ˣ := fun y => (mem_filter.mp y.property).2.1.unit
    have he (y : R) : ((v y)^D : (ZMod n)ˣ).val = a := (mem_filter.mp y.property).2.2
    let u : R := ⟨x,hx⟩
    have ht (y : R) : v y / v u ∈ kernel D (ZMod n)ˣ := by
      change (v y / v u)^D = 1
      rw [div_pow,div_eq_one]
      exact Units.ext ((he y).trans (he u).symm)
    let f : R → kernel D (ZMod n)ˣ := fun y => ⟨_,ht y⟩
    have hi : Function.Injective f := by
      intro y z h
      have h1 : v y / v u = v z / v u := congrArg Subtype.val h
      exact Subtype.ext (congrArg Units.val (div_left_inj.mp h1))
    have hl := (Nat.card_le_card_of_injective f hi).trans (bound hD (NeZero.pos n))
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hl
  simp [not_nonempty_iff_eq_empty.mp h]

theorem totient_lower (n : ℕ) : n ≤ n.totient * 2^n.primeFactors.card := by
  have hh : 0 < ∏ p ∈ n.primeFactors, (p-1) := prod_pos fun p h =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt
  apply Nat.le_of_mul_le_mul_right _ hh
  rw [← Nat.totient_mul_prod_primeFactors,mul_assoc,← prod_const,← prod_mul_distrib]
  exact Nat.mul_le_mul_left _ (prod_le_prod fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega)

theorem price [NeZero n] (hD : 0 < D) (a : ZMod n) :
    ((fiber D a).card:ℝ) / n.totient ≤ weight (4*D) n / n := by
  have hn := NeZero.pos n
  have ht := Nat.totient_pos.mpr hn
  rw [div_le_div_iff₀ (by positivity) (by positivity),weight]
  have hh := Nat.mul_le_mul (size hD a) (totient_lower n)
  rw [mul_left_comm,← mul_pow,show (2*D)*2 = 4*D by omega,mul_comm n.totient] at hh
  exact_mod_cast hh

end UnitsPower

end PowerClasses
