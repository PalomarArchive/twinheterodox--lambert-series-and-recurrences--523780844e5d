module

public import LambertDigits.Sieve
public import LambertDigits.Squares

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset MeasureTheory

namespace Digits

theorem prime_valid : valid primes := fun _ hp => (mem_filter.mp hp).2

theorem volume_union {P Q : Finset ℕ} (hd : Disjoint P Q) :
    period (P ∪ Q) = period P * period Q := prod_union hd

theorem volume_eq : period primes * width = vol := by
  have hd : Disjoint large {3,2} := by
    simp only [disjoint_left,large,mem_filter,mem_Ico,mem_insert,mem_singleton]
    omega
  rw [prime_union,volume_union hd,
    show period {3,2} = 36 by decide,combined_correct.volume,mul_comm combined.size 36]
  rfl

theorem floor_shift (d i : ℕ) :
    ⌊(2:ℝ)^14 * ((2:ℝ)^i / (2^d-1))⌋ = (shift d i : ℤ) := by
  have he : (2:ℝ)^d-1 = ((2^d-1:ℕ):ℝ) := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    rfl
  rw [← mul_div_assoc,← pow_add,he,Int.floor_div_natCast,
      show (2:ℝ)^(14+i) = ((2^(14+i):ℕ):ℝ) by push_cast; rfl,
      Int.floor_natCast,shift,Int.natCast_ediv]

theorem grid_residue (x : Ω) :
    grid 14 cutoff x = (offset primes (residue (period primes) x) : ℝ) / width := by
  unfold grid cutoff
  rw [sum_squares (fun d h => by simp [randomTerm,coeff,selection,h]) 30000]
  rw [offset,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro p hp
  have h : p.Prime := prime_valid p hp
  have hs : p^2 ∈ squares := ⟨p,h,rfl⟩
  have he := compatible_mod (p^2) (period primes) (pow_pos h.pos _) prime_valid.pos
    (dvd_prod_of_mem (fun p => p^2) hp) x
  rw [randomTerm,← he,phase_period,coeff,selection,ite_eq_left hs,Int.cast_one,one_mul,phase]
  rw [Nat.cast_ofNat,floor_shift,Int.cast_natCast]
  norm_num only [width,Nat.cast_ofNat,show (2:ℝ)^14=16384 by norm_num]

theorem grid_mean (f : ℝ → ℝ) :
    (∫ x, f (grid 14 cutoff x) ∂uniform) =
      (∑ i ∈ range (period primes), f ((offset primes i:ℝ)/width)) / period primes := by
  simp_rw [grid_residue]
  exact integrate_residue _ prime_valid.pos (fun i => f ((offset primes i:ℝ)/width))

end Digits
end LambertDigits
