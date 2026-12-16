module

public import SignedPairs.Basic
public import PrimeWords.Expansion
public import Mathlib.Data.Finset.NatDivisors

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

open PrimeWords

def Supported (f : ℕ → ℤ) := ∀ n, f n ≠ 0 → admissible n

def cross (f : ℕ → ℤ) (x y : ℕ) :=
  ∑ p ∈ x.primeFactors, ∑ q ∈ y.primeFactors, f (p*q)

variable {f : ℕ → ℤ} {x y : ℕ}

theorem Supported.unit (hf : Supported f) : f 1 = 0 := by
  by_contra he
  rcases hf 1 he with hp|⟨p,q,hp,hq,h⟩
  · exact Nat.not_prime_one hp
  exact hp.not_dvd_one (h.symm ▸ (dvd_mul_right p q))

theorem two (h : admissible (x*y)) (hx : x ≠ 1) (hy : y ≠ 1) :
    x.Prime ∧ y.Prime := by
  rcases h with hp|⟨p,q,hp,hq,h⟩
  · rcases Nat.prime_mul_iff.mp hp with h|h
    · exact (hy h.2).elim
    exact (hx h.2).elim
  have sp (w v : ℕ) (hw : p ∣ w) (hv : v ≠ 1) (eq : w*v = p*q) :
      w.Prime ∧ v.Prime := by
    obtain ⟨d,rfl⟩ := hw
    rw [mul_assoc] at eq
    obtain rfl := Nat.eq_of_mul_eq_mul_left hp.pos eq
    obtain he|he := Nat.prime_mul_iff.mp hq
    · exact (hv he.2).elim
    rw [he.2,mul_one]
    exact ⟨hp,he.1⟩
  rcases hp.dvd_mul.mp (show p ∣ x*y by rw [h];exact dvd_mul_right ..) with hd|hd
  · exact sp x y hd hy h
  exact (sp y x hd hx (by rw [mul_comm,h])).symm

theorem pf (n : ℕ) : n.primeFactors = n.divisors.filter Nat.Prime := by
  ext; simp [Nat.mem_primeFactors,Nat.mem_divisors,and_comm,and_left_comm]

theorem Supported.product (hf : Supported f) (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) :
    contribution f (x*y) = contribution f x + contribution f y + cross f x y := by
  have step (i j : ℕ) : f (i*j) =
      (if j=1 then f i else 0) + (if i=1 then f j else 0) +
      (if i.Prime then if j.Prime then f (i*j) else 0 else 0) := by
    by_cases hi : i=1
    · simp [hi,hf.unit,Nat.not_prime_one]
    by_cases hj : j=1
    · simp [hj,hf.unit,Nat.not_prime_one]
    by_cases hh : f (i*j) = 0
    · simp [hi,hj,hh]
    have tp := two (hf _ hh) hi hj
    simp [hi,hj,tp]
  unfold contribution cross
  rw [Nat.divisors_mul,Finset.mul_def,sum_image hc.mul_injOn_divisors,sum_product]
  conv_lhs => enter [2,i,2,j]; rw [step]
  simp only [sum_add_distrib]
  rw [pf,pf,sum_filter]
  simp only [sum_filter]
  congr 1
  congr 1
  · simp [Nat.mem_divisors,hy.ne']
  · rw [sum_comm]
    simp [Nat.mem_divisors,hx.ne']
  apply sum_congr rfl
  intro i _
  by_cases h : i.Prime <;> simp [h]

theorem cross_split (f : ℕ → ℤ) (hc : x.Coprime y) (hx : 0 < x) (hy : 0 < y) (d) :
    cross f d (x*y) = cross f d x + cross f d y := by
  rw [cross,cross,cross,Nat.primeFactors_mul hx.ne' hy.ne',← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  apply sum_union
  apply disjoint_left.mpr
  intro q hq hq'
  exact (Nat.prime_of_mem_primeFactors hq).coprime_iff_not_dvd.mp
    (hc.coprime_dvd_left (Nat.mem_primeFactors.mp hq).2.1) (Nat.mem_primeFactors.mp hq').2.1

end SignedPairs
