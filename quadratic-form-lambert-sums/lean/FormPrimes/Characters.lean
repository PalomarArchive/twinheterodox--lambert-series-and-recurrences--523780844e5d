module

public import FormPrimes.Isolate
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Nat.Squarefree

@[expose] public section
noncomputable section
namespace FormPrimes
open Finset
open scoped Classical

open scoped NumberTheorySymbols

theorem sign_choice {q : ℕ} (hq : q.Prime) (ho : q ≠ 2) (v : ℤ) (hv : v = 1 ∨ v = -1) :
    ∃ b : ℕ, b.Coprime q ∧ ∀ p : ℕ, p ≡ b [MOD q] → J((p:ℤ) | q) = v := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨z,hz⟩ : ∃ z : ZMod q, quadraticChar (ZMod q) z = v := by
    rcases hv with rfl|rfl
    · exact ⟨1,map_one _⟩
    · exact quadraticChar_exists_neg_one (by rwa [ZMod.ringChar_zmod_n])
  refine ⟨z.val,?_,?_⟩
  · apply Nat.Coprime.symm
    rw [hq.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
    intro h
    rw [h,MulChar.map_zero] at hz
    omega
  intro p hp
  rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast,
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hp,ZMod.natCast_zmod_val,hz]

theorem sign_eight (v w : ℤ) (hv : v = 1 ∨ v = -1) (hw : w = 1 ∨ w = -1) :
    ∃ a : ℕ, a.Coprime 8 ∧ a % 2 = 1 ∧ J(-1 | a) = v ∧ J(2 | a) = w := by
  rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
  · exact ⟨1,by norm_num⟩
  · exact ⟨5,by rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by decide) : Odd 5),
      jacobiSym.at_two (Nat.odd_iff.mpr (by decide) : Odd 5)]; decide⟩
  · exact ⟨7,by rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by decide) : Odd 7),
      jacobiSym.at_two (Nat.odd_iff.mpr (by decide) : Odd 7)]; decide⟩
  · exact ⟨3,by rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by decide) : Odd 3),
      jacobiSym.at_two (Nat.odd_iff.mpr (by decide) : Odd 3)]; decide⟩

theorem reduce_eight {a p : ℕ} (ha : a % 2 = 1) (hp : p ≡ a [MOD 8]) :
    p % 2 = 1 ∧ p % 4 = a % 4 ∧ J(-1 | p) = J(-1 | a) ∧ J(2 | p) = J(2 | a) := by
  have h2 : p % 2 = 1 := (show p % 2 = a % 2 from hp.of_dvd (by decide : 2 ∣ 8)).trans ha
  have h4 : p % 4 = a % 4 := hp.of_dvd (by decide : 4 ∣ 8)
  have ap := Nat.odd_iff.mpr ha
  have pp := Nat.odd_iff.mpr h2
  refine ⟨h2,h4,?_,?_⟩
  · rw [jacobiSym.mod_right _ pp,jacobiSym.mod_right _ ap]
    exact congrArg _ h4
  · rw [jacobiSym.mod_right _ pp,jacobiSym.mod_right _ ap]
    exact congrArg _ (show p%8 = a%8 from hp)

theorem transports {m a b : ℕ} (h : a ≡ b [MOD m]) (hb : b.Coprime m) : a.Coprime m :=
  h.gcd_eq.trans hb

theorem prescribe (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q ∧ q ≠ 2)
    (a : ℕ) (ha : a.Coprime 8) (r : ℕ) :
    ∃ b : ℕ, b.Coprime (8 * ∏ q ∈ s, q) ∧
    ∀ p : ℕ, p ≡ b [MOD 8 * ∏ q ∈ s, q] → p ≡ a [MOD 8] ∧
       ∀ q ∈ s, J((p:ℤ) | q) =
         (if q % 4 = 3 ∧ a % 4 = 3 then -(if q = r then -1 else 1)
          else if q = r then -1 else 1) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨a,by simpa using ha,by simp⟩
  | @insert q s hq ih =>
    have hs' := fun t (ht : t ∈ s) => hs t (mem_insert_of_mem ht)
    obtain ⟨b,hb,hp⟩ := ih hs'
    obtain ⟨hq',ho⟩ := hs q (mem_insert_self _ _)
    obtain ⟨c,hc,ht⟩ := sign_choice hq' ho
      (if q % 4 = 3 ∧ a % 4 = 3 then -(if q = r then -1 else 1)
       else if q = r then -1 else 1) (by split_ifs <;> omega)
    have hd : q.Coprime (8 * ∏ t ∈ s, t) := by
      refine Nat.Coprime.mul_right ?_ (Nat.Coprime.prod_right (fun t h =>
        (Nat.coprime_primes hq' (hs' t h).1).2 (fun e => hq (e ▸ h))))
      exact ((Nat.coprime_primes hq' Nat.prime_two).2 ho).pow_right 3
    obtain ⟨d,hdc,hdb⟩ := Nat.chineseRemainder hd c b
    rw [prod_insert hq, mul_left_comm 8 q]
    refine ⟨d,(transports hdc hc).mul_right (transports hdb hb),?_⟩
    intro p h
    obtain ⟨hp8,hps⟩ := hp p ((h.of_dvd (dvd_mul_left _ _)).trans hdb)
    refine ⟨hp8,?_⟩
    intro t hit
    rcases mem_insert.mp hit with rfl|hit
    · exact ht p ((h.of_dvd (dvd_mul_right _ _)).trans hdc)
    exact hps _ hit

end FormPrimes
