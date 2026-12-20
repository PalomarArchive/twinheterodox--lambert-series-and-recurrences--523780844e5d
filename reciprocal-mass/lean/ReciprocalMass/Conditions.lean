module

public import ReciprocalMass.Sites

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real Filter Scale
open scoped Classical Topology

variable {a : ℕ → ℤ} {r : Record a} {t K δ : ℝ}

structure Conditions (r : Record a) (t K δ : ℝ) where
  J : ℕ
  H : ℕ
  D : ℕ
  P : ℝ
  R : ℝ
  large : 1000 ≤ t
  short : (J:ℝ) ≤ t
  far : 10*t ≤ H
  inside : (H:ℝ) ≤ radius (t/2)/2
  safe : r.t+J ≤ D
  twice : 2*J ≤ D
  enough : r.size ≤ D
  small : (D:ℝ) ≤ t/100000
  big : 60000*t ≤ D*log D
  margin : width t + log (2*t) ≤ t/4
  bill : 2*J*(30+9*log (2*t)) ≤ t/100
  power : 1 ≤ P
  cost : r.rate*J*R ≤ t/1024
  pos : 0 < R
  low : 16*R/t ≤ δ
  wide : 16*R/t*width t ≤ δ
  fall : P * exp (-(J:ℝ)/4) ≤ δ
  product : cap r.size J ≤ K * log t^3

namespace Conditions
variable (B : Conditions r t K δ)

def Z (_B : Conditions r t K δ) := ⌊exp (2*t)⌋₊
def S (_B : Conditions r t K δ) := through (support a) (radius t)
def U := B.S.filter fun e => Rough B.Z (rest (wheel B.D) e) ∧
  (Nat.gcd e (wheel B.D):ℝ) ≤ K * log t ^ 3

include B in
theorem ht : 0 < t := by linarith [B.large]

theorem horizon : B.J ≤ B.H := by
  have h : (B.J:ℝ) ≤ B.H := by linarith [B.short,B.far,B.large]
  exact_mod_cast h

theorem oneD : 1 < B.D := by
  have h := B.enough
  unfold Record.size at h
  nlinarith

theorem high : (B.Z:ℝ) ≤ exp (2*t) := Nat.floor_le (exp_pos _).le

theorem order : B.D ≤ B.Z := by
  apply Nat.le_floor
  linarith [B.small,B.large,add_one_le_exp (2*t)]

theorem medium : 3 ≤ B.Z := by
  apply Nat.le_floor
  norm_num
  linarith [B.large,add_one_le_exp (2*t)]

include B in
theorem few_exp : 8*t ≤ exp t := by
  have ht := B.ht
  have he := add_one_le_exp (t/2)
  rw [show t = t/2+t/2 by ring,exp_add]
  nlinarith [B.large, mul_self_le_mul_self (by linarith : 0 ≤ t/2+1) he]

theorem covered : (B.Z:ℝ) ≤ radius t :=
  B.high.trans (exp_le_exp.mpr (by linarith [B.few_exp,B.large]))

theorem memS {e : ℕ} :
    e ∈ B.S ↔ 0 < e ∧ (e:ℝ) ≤ radius t ∧ a e ≠ 0 :=
  mem_through (exp_pos _).le

theorem local_mass : ∑ e ∈ B.U, unitMass e ≤ restricted (support a) K (radius t) := by
  unfold unitMass restricted mass
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro e he
  obtain ⟨hs,⟨hv,hv'⟩,hh⟩ := mem_filter.mp he
  obtain ⟨he₀,he',ha⟩ := B.memS.mp hs
  refine (mem_through (exp_pos _).le).mpr ⟨he₀,he',ha,?_⟩
  have hx : T (radius t) = t := by rw [T,radius,log_exp,log_exp]
  have hz : cutoff (radius t) = exp (2*t) := by
    rw [cutoff,radius,log_exp,sq,← exp_add,two_mul]
  rw [hx,hz]
  refine ⟨_,_,(rest_mul (wheel B.D) e).symm,
    Nat.gcd_pos_of_pos_right _ (wheel_pos _),hh,hv,?_⟩
  intro p hp hd
  exact Nat.lt_of_floor_lt (hv' p (hp.mem_primeFactors hd (by omega)))

theorem size_bound {j : ℕ} (hj : j ≤ B.J) :
    B.D * (r.size * (j+1)^3) ≤ B.D^16 := by
  have hs : j+1 ≤ B.D := by have := B.safe; have := r.pos; omega
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul B.enough (Nat.pow_le_pow_left hs 3))).trans ?_
  rw [show B.D*(B.D*B.D^3) = B.D^5 by ring]
  exact Nat.pow_le_pow_right (by have := B.oneD; omega) (by decide)

structure FitsList (d : ℕ → ℕ) (site : ℕ) : Prop where
  tracks : Tracks (wheel B.D) site d
  pos : ∀ j, 0 < d j
  cap : ∀ j ≤ B.H, d j ≤ r.size * (j+1)^3
  primes : ∀ j ≤ B.J, ∀ p : ℕ, p.Prime → p ∣ d j → p ≤ B.D
  price : ∑ e ∈ B.U, dues d B.J (wheel B.D) e ≤ t/1024

end Conditions
end ReciprocalMass.Sieve
