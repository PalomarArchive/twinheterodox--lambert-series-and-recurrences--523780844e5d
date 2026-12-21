module

public import RareRepeats.Wheel

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Mesh
variable {P : Finset ℕ} {H Y p j : ℕ}

theorem Primes.product (h : Primes H P) {n : ℕ} (hd : ∀ p ∈ P, p ∣ n) : packet P ∣ n := by
  unfold packet
  have hh := h.prime
  clear h
  induction P using Finset.induction_on with
  | empty => simp
  | @insert u U hu ih =>
    rw [prod_insert hu]
    have hc : u.Coprime (∏ p ∈ U, p) := Nat.Coprime.prod_right fun v hv =>
      (Nat.coprime_primes (hh u (mem_insert_self ..)) (hh v (mem_insert_of_mem hv))).mpr
        (fun e => hu (e ▸ hv))
    exact hc.mul_dvd_of_dvd_of_dvd (hd u (mem_insert_self ..))
      (ih (fun p hp => hd p (mem_insert_of_mem hp)) (fun p hp => hh p (mem_insert_of_mem hp)))

theorem Align.common (h : Align H P Y) (hj : 4 ≤ j) :
    (Y+j).gcd (wheel H P) ∣ j * (j-4)^2 := by
  have eq : Y+j ≡ j [MOD (F H)^2] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr h.low).add_right j
  unfold wheel
  rw [((h.sep.pow_left 2).pow_right 2).gcd_mul,eq.gcd_eq]
  apply Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _)
  let d := (Y+j).gcd (packet P ^ 2)
  have h1 : d ∣ Y+j := Nat.gcd_dvd_left _ _
  have h2 : d ∣ (Y+4)^2 :=
    (Nat.gcd_dvd_right _ _).trans (pow_dvd_pow_of_dvd (h.product fun _ hp => h.factor hp) 2)
  have h3 : d ∣ (Y+j)*((Y+4)+(j-4)) := dvd_mul_of_dvd_left h1 _
  have h4 : (Y+j)*((Y+4)+(j-4)) = (Y+4)^2+2*((Y+4)*(j-4))+(j-4)^2 := by
    conv => lhs; lhs; rw [show Y+j = (Y+4)+(j-4) by omega]
    ring
  have hx : d ∣ (Y+j)*(j-4) := dvd_mul_of_dvd_left h1 _
  have hw : d ∣ (Y+4)^2 + 2*((Y+j)*(j-4)) := dvd_add h2 (dvd_mul_of_dvd_right hx _)
  have ee : (Y+4)^2 + 2*((Y+j)*(j-4)) = (Y+j)*((Y+4)+(j-4)) + (j-4)^2 := by
    conv => lhs; rhs; rhs; lhs; rw [show Y+j = (Y+4)+(j-4) by omega]
    rw [h4]
    ring
  rw [ee] at hw
  exact (Nat.dvd_add_right h3).mp hw

theorem Align.gcd_bound (h : Align H P Y) (hj : 4 < j) :
    (Y+j).gcd (wheel H P) ≤ j^3 := by
  refine (Nat.le_of_dvd (Nat.mul_pos (by omega) (pow_pos (by omega) _)) (h.common hj.le)).trans ?_
  rw [show j^3 = j*j^2 by ring]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end Mesh
end RareRepeats
