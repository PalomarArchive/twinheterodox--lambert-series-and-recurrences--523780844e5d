module

public import RareRepeats.Screen.Uniform
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Mesh

def F (H : ℕ) := (2*H).factorial
def packet (P : Finset ℕ) := ∏ p ∈ P, p
def wheel (H : ℕ) (P : Finset ℕ) := (F H)^2 * (packet P)^2

structure Primes (H : ℕ) (P : Finset ℕ) : Prop where
  high : 4 ≤ H
  prime : ∀ p ∈ P, Nat.Prime p
  large : ∀ p ∈ P, 2*H < p

structure Align (H : ℕ) (P : Finset ℕ) (Y : ℕ) : Prop extends Primes H P where
  low : (F H)^2 ∣ Y
  mark : ∀ p ∈ P, Y+4 ≡ p [MOD p^2]

variable {P : Finset ℕ} {H Y p : ℕ}

theorem mem_packet (hp : p ∈ P) : p ∣ packet P :=
  dvd_prod_of_mem (fun p => p) hp

theorem Primes.unroll (h : Primes H P) (hp : Nat.Prime p) (hd : p ∣ packet P) : p ∈ P := by
  by_contra hn
  apply (hp.coprime_iff_not_dvd.mp _) hd
  exact Nat.Coprime.prod_right fun t ht =>
    (Nat.coprime_primes hp (h.prime t ht)).mpr (fun e => hn (e ▸ ht))

theorem Primes.sep (h : Primes H P) : (F H).Coprime (packet P) := by
  apply Nat.Coprime.prod_right
  intro t ht
  apply Nat.Coprime.symm
  rw [(h.prime t ht).coprime_iff_not_dvd]
  exact fun d => (h.large t ht).not_ge ((h.prime t ht).dvd_factorial.mp d)

theorem Primes.pos (h : Primes H P) : 0 < packet P :=
  prod_pos fun t ht => (h.prime t ht).pos

theorem Primes.wpos (h : Primes H P) : 0 < wheel H P :=
  Nat.mul_pos (pow_pos (Nat.factorial_pos _) _) (pow_pos h.pos _)

theorem Primes.arrange (h : Primes H P) : ∃ Y, Align H P Y := by
  have cop : (P : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun p => p^2)) :=
    fun u hu v hv ne =>
      (((Nat.coprime_primes (h.prime _ hu) (h.prime _ hv)).mpr ne).pow_left 2).pow_right 2
  obtain ⟨b,hb⟩ := Nat.chineseRemainderOfFinset (fun p => p-4) (fun p => p^2) P
    (fun t ht => pow_ne_zero 2 (h.prime _ ht).ne_zero) cop
  obtain ⟨y,hy,hz⟩ := Nat.chineseRemainder ((h.sep.pow_left 2).pow_right 2) 0 b
  refine ⟨y,h,Nat.modEq_zero_iff_dvd.mp hy,?_⟩
  intro t ht
  have ht4 : 4 ≤ t := by have := h.high; have := h.large t ht; omega
  have eq := ((hz.of_dvd (pow_dvd_pow_of_dvd (mem_packet ht) 2)).trans (hb t ht)).add_right 4
  rwa [Nat.sub_add_cancel ht4] at eq

theorem Align.move (h : Align H P Y) {Z : ℕ} (hZ : Z ≡ Y [MOD wheel H P]) :
    Align H P Z := by
  refine ⟨h.toPrimes,(hZ.dvd_iff (dvd_mul_right _ _)).mpr h.low,?_⟩
  intro p hp
  exact ((hZ.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (mem_packet hp) 2) _)).add_right 4).trans
    (h.mark p hp)

theorem Align.factor (h : Align H P Y) {p : ℕ} (hp : p ∈ P) : p ∣ Y+4 :=
  ((h.mark p hp).dvd_iff (dvd_pow_self _ (by decide : 2 ≠ 0))).mpr dvd_rfl

end Mesh
end RareRepeats
