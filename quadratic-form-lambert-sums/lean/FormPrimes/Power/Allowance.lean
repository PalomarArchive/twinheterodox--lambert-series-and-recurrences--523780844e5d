module

public import FormPrimes.Power.RowTest

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular
open Real
open Sieve (short harmonic allowed_cost)
variable {Q k W D n : ℕ} {t : ℝ} {A : Rules} {S : Finset ℕ} {Y : RowPoly D}

def permitted (Q W k : ℕ) (t : ℝ) := (Icc 1 (W^2)).filter fun p : ℕ =>
  Nat.Prime p ∧ p.Coprime Q ∧ (p ≤ k ∨ t/(k:ℝ)^2 < log p)

def Protect (A : Rules) (S : Finset ℕ) (Y : RowPoly D) (t : ℝ) (k : ℕ) :=
  ∀ p : ℕ, Nat.Prime p → k < p → log p ≤ t/(k:ℝ)^2 → p ∈ S ∧ Y.roots p ⊆ A p

theorem Protect.permitted (h : Protect A S Y t k) (hu : n.Coprime (packet S))
    (hq : (Y.value n).natAbs.Coprime Q) (hn : ∀ p ∈ S, (n:ZMod p) ∉ A p)
    (p : ℕ) (hp : p.Prime) (hl : p ≤ W^2) (hd : p ∣ Y.trimmed n) :
    p ∈ permitted Q W k t := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,hl⟩,hp,hq.of_dvd_left
    (hd.trans (Y.trim_dvd _)),?_⟩
  exact or_iff_not_imp_left.mpr fun h' => lt_of_not_ge fun he => by
    obtain ⟨hs,hx⟩ := h p hp (lt_of_not_ge h') he
    exact hn p hs (hx (Y.root hp (hu.of_dvd_right (dvd_prod_of_mem id hs)) hd))

theorem permitted_coprime {d : ℕ} (h : d ∈ short (W^2) (permitted Q W k t)) :
    d.Coprime Q := by
  have hh := (mem_Icc.mp (mem_filter.mp h).1).1
  apply Nat.coprime_of_dvd
  intro p hp hd
  have hx := (mem_filter.mp h).2 (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)
  exact hp.coprime_iff_not_dvd.mp (mem_filter.mp hx).2.2.1

def factorCost (D k : ℕ) := (exp 18 * (k:ℝ)^49)^(8*D+1)

theorem permitted_cost (D Q : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hw : log ((W:ℝ)^2) ≤ k*t) :
    exp ((8*D+1)*harmonic (permitted Q W k t)) ≤ factorCost D k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have ht0 : 0 < t := by linarith
  have hh := allowed_cost (S:=permitted Q W k t) hk (by decide : 1 ≤ 1)
    (by positivity : 0 < t/(k:ℝ)^2)
    ((div_le_self ht0.le (one_le_pow₀ hk')).trans (le_mul_of_one_le_left ht0.le hk'))
    (by
      intro p hp
      obtain ⟨hx,hy,_,hz⟩ := mem_filter.mp hp
      have hh := (mem_Icc.mp hx).2
      have he : (p:ℝ) ≤ (W:ℝ)^2 := by exact_mod_cast hh
      exact ⟨hy,(log_le_log (by exact_mod_cast hy.pos) he).trans hw,
        hz.imp_right Or.inr⟩)
  rw [log_mul hk0.ne' ht0.ne',log_div ht0.ne' (by positivity),log_pow] at hh
  simp only [Nat.divisors_one,card_singleton,Nat.cast_one,log_one,Nat.cast_ofNat] at hh
  unfold factorCost
  rw [← log_le_log_iff (by positivity) (by positivity),log_exp,log_pow,
    log_mul (by positivity) (by positivity),log_exp,log_pow]
  push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Modular

end PowerClasses
