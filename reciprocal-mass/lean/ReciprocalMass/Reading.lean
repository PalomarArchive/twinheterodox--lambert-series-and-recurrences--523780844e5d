module

public import ReciprocalMass.Aggregate

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real Scale
open scoped Classical

def cap (C : ℝ) (j : ℕ) := C * ((j:ℝ)+1)^3

structure Reading extends Window where
  coeff : ℕ → ℤ
  site : ℕ
  H : ℕ
  P : ℝ
  C : ℝ
  δ : ℝ
  r : ℝ
  r₀ : ℝ
  S : Finset ℕ
  shortH : J ≤ H
  inside : (H:ℝ) ≤ radius u/2
  power : 1 ≤ P
  const : 1 ≤ C
  smallD : 1 < D
  bigD : 60000*t ≤ D*log D
  rpos : 0 ≤ r
  rlow : r ≤ δ
  rwidth : r*width t ≤ δ
  r₀pos : 0 ≤ r₀
  r₀low : r₀ ≤ P
  global_mass : ∑ v ∈ S, unitMass v ≤ P
  zone : Zone S unitMass r₀ u
  local_zone : Zone U unitMass r u
  full : ∀ v : ℕ, 0 < v → (v:ℝ) < radius u → coeff v ≠ 0 → v ∈ S
  entry : ∀ j ∈ Icc 1 H, ∀ n : ℕ, n ≡ site [MOD W] → (Nat.gcd (n+j) W:ℝ) ≤ cap C j
  prescribed : ∀ j ∈ Icc 1 J, ∀ n : ℕ, n ≡ site [MOD W] → Nat.gcd (n+j) W = d j
  extra : ∀ j ∈ Icc 1 J, ∀ n : ℕ, n ≡ site [MOD W] → ∀ e ∈ S,
    e ∣ n+j → ¬ e ∣ d j → Rough Z (rest W e) → e ∈ U
  precision : ∀ j ∈ Icc 1 J, ∀ n : ℕ, n ≡ site [MOD W] → ∀ p : ℕ,
    Nat.Prime p → p ≤ D → p * Nat.gcd (n+j) W ∣ n+j → False

namespace Reading
variable (A : Reading) {j n v : ℕ}

def initial := A.U.filter (fun v : ℕ => radius A.z ≤ v ∧ (v:ℝ) < A.M)

def later := A.S.filter (fun v : ℕ => 0 < v ∧ (v:ℝ) < A.M)

theorem cap_ge (j : ℕ) : 1 ≤ cap A.C j :=
  one_le_mul_of_one_le_of_one_le A.const (one_le_pow₀ (by simp))

theorem short_j (hj : j ∈ Icc 1 A.H) : (j:ℝ) ≤ A.M/2 :=
  (Nat.cast_le.mpr (mem_Icc.mp hj).2).trans A.inside

theorem first_j (hj : j ∈ Icc 1 A.J) : j ∈ Icc 1 A.H :=
  mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans A.shortH⟩

theorem member (hn : n ∈ range A.R) (hj : j ∈ Icc 1 A.H)
    (hv : v ∈ (n+j).divisors) (ha : A.coeff v ≠ 0) : v ∈ A.later := by
  have he : (v:ℝ) ≤ ↑(n+j:ℕ) := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hv).2) (Nat.mem_divisors.mp hv).1
  have ht : (n:ℝ) < A.R := by exact_mod_cast mem_range.mp hn
  have hx : (v:ℝ) < A.M := by push_cast at he; linarith [A.short_j hj,A.Rupper]
  have hp := Nat.pos_of_mem_divisors hv
  exact mem_filter.mpr ⟨A.full v hp hx ha,hp,hx⟩

theorem large_part (hj : j ∈ Icc 1 A.J) (h : A.pass A.site n)
    (hd : v ∣ n+j) (he : ¬ v ∣ A.d j) : Rough A.Z (rest A.W v) := by
  have hg := A.prescribed j hj n h.1
  have h₀ : 0 < n+j := by have := (mem_Icc.mp hj).1; omega
  have h₁ := Nat.pos_of_dvd_of_pos hd h₀
  have hh := Nat.dvd_gcd ((Nat.gcd_dvd_left v A.W).trans hd) (Nat.gcd_dvd_right v A.W)
  have hc : rest A.W v * Nat.gcd (n+j) A.W ∣ n+j := by
    have hg' : Nat.gcd v A.W = Nat.gcd v (Nat.gcd (n+j) A.W) := by
      rw [← Nat.gcd_assoc,Nat.gcd_eq_left hd]
    have hl : Nat.lcm v (Nat.gcd (n+j) A.W) ∣ n+j :=
      Nat.lcm_dvd hd (Nat.gcd_dvd_left ..)
    have heq : rest A.W v * Nat.gcd (n+j) A.W = Nat.lcm v (Nat.gcd (n+j) A.W) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left A.W h₁)
      rw [← mul_assoc,rest_mul]
      conv => rhs; lhs; rw [hg']
      rw [Nat.gcd_mul_lcm]
    rwa [heq]
  constructor
  · have hp : 0 < rest A.W v :=
      Nat.div_pos (Nat.le_of_dvd h₁ (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ h₁)
    by_contra! hx
    have h' := rest_mul A.W v
    rw [show rest A.W v = 1 by omega,mul_one] at h'
    exact he (by rw [← hg,← h']; exact hh)
  intro p hp
  obtain ⟨hp',hv,_⟩ := Nat.mem_primeFactors.mp hp
  have hx : A.D < p := lt_of_not_ge fun hl =>
    A.precision j hj n h.1 p hp' hl ((mul_dvd_mul hv (dvd_refl _)).trans hc)
  by_contra! hl
  exact h.2 (j,p) (mem_union_right _ (mem_product.mpr ⟨hj,mem_band.mpr ⟨hp',hx,hl⟩⟩))
    (hv.trans ((rest_dvd ..).trans hd))

theorem first_member (hn : n ∈ range A.R) (hj : j ∈ Icc 1 A.J)
    (h : A.pass A.site n) (hv : v ∈ (n+j).divisors) (he : ¬ v ∣ A.d j)
    (ha : A.coeff v ≠ 0) : v ∈ A.initial := by
  obtain ⟨hv',_,hm⟩ := mem_filter.mp (A.member hn (A.first_j hj) hv ha)
  have hd := (Nat.mem_divisors.mp hv).1
  have hu := A.extra j hj n h.1 v hv' hd he (A.large_part hj h hd he)
  refine mem_filter.mpr ⟨hu,le_of_not_gt ?_,hm⟩
  intro hl
  have hh : Nat.gcd v A.W ∣ A.d j := by
    rw [← A.prescribed j hj n h.1]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left v A.W).trans hd) (Nat.gcd_dvd_right ..)
  have hf : (j,rest A.W v) ∈ rules A.d A.J A.W v :=
    mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hh⟩,rfl⟩
  exact h.2 _ (mem_union_left _ (mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨hu,hl⟩,hf⟩))
    ((rest_dvd ..).trans hd)

end Reading
end ReciprocalMass.Sieve
