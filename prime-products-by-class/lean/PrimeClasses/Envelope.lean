module

public import PrimeClasses.Cancellation

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]

open PrimeProducts (envelope far_count decay)
variable (C : ι → Set ℕ)

omit [Fintype ι] in
theorem le_count (n : ℕ) (i : ι) : counts C n i ≤ n.primeFactors.card :=
  card_filter_le _ _

theorem envelope_bound (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (d b K J k y e m : ℕ)
    (hd : ∀ j ∈ I, deg j ≤ d) (hb : 2 ≤ b) (hj : 0 < J)
    (hy : K+1 ≤ y) (he : 4*y ≤ 2^e) (hk : K + 2*(e*d) ≤ J)
    (hm : m ≤ (2^y)^2)
    (hs : k+K+1 ≤ J → ∀ i, counts C (m+(k+K+1)) i ≤ J) :
    |(form I z (counts C (m+(k+K+1))):ℝ)| * ((b:ℝ)⁻¹)^k ≤
      mass I z * (J:ℝ)^d * envelope d k := by
  have hm' : 0 ≤ mass I z := sum_nonneg fun _ _ => abs_nonneg _
  have hJ : (1:ℝ) ≤ J := by exact_mod_cast hj
  obtain ⟨hr,hr',_⟩ := PrimePowersLambert.base b hb
  by_cases h : k+K+1 ≤ J
  · refine mul_le_mul (form_bound _ _ _ _ _ hd (fun i => by exact_mod_cast hs h i) hJ) ?_
      (by positivity) (by positivity)
    unfold envelope
    exact (pow_le_pow_left₀ hr.le (by linarith : (b:ℝ)⁻¹ ≤ 3/4) k).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp)))
  have hi := (far_count y K m k hy hm).trans (Nat.mul_le_mul_right _ he)
  have hh := form_bound I z d (counts C (m+(k+K+1))) ((2:ℝ)^e*(k+1)) hd
    (fun i => by exact_mod_cast (le_count C _ i).trans hi) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by simp))
  calc
    _ ≤ mass I z * ((2:ℝ)^e*(k+1))^d * (1/2:ℝ)^k :=
      mul_le_mul hh (pow_le_pow_left₀ hr.le hr' k) (by positivity) (by positivity)
    _ = mass I z * ((k:ℝ)+1)^d * (((2:ℝ)^e)^d * (1/2:ℝ)^k) := by rw [mul_pow];ring
    _ ≤ mass I z * ((k:ℝ)+1)^d * (3/4:ℝ)^k :=
      mul_le_mul_of_nonneg_left (decay e d k (by omega)) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc,← envelope]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hm' (one_le_pow₀ hJ))
        (by unfold envelope;positivity)

end PrimeClasses
