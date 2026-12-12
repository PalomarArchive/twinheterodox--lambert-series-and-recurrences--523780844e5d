module

public import PrimeProducts.Leading

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

def envelope (d k : ℕ) : ℝ := ((k:ℝ)+1)^d * (3/4)^k

theorem envelope_sum (d : ℕ) : Summable (envelope d) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one d (r := (3/4:ℝ)) (by norm_num)
  apply (((summable_nat_add_iff 1).mpr h).mul_right (4/3:ℝ)).congr
  intro k
  rw [envelope,Nat.cast_add,Nat.cast_one,pow_succ]; ring

theorem omega_bound (n m : ℕ) (hn : 0 < n) (h : n ≤ 2^m) : n.primeFactors.card ≤ m := by
  have he : 2^n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    rw [← prod_const]
    exact prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (he.trans ((Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)).trans h))

theorem far_count (y K m k : ℕ) (hy : K+1 ≤ y) (hm : m ≤ (2^y)^2) :
    (m+(k+K+1)).primeFactors.card ≤ 4*y*(k+1) := by
  have h₁ : (2^y)^2 = 2^(y*2) := by rw [pow_mul]
  have h₂ : ∀ z : ℕ, m+z ≤ 2^(y*2+z) := by
    intro z
    induction z with
    | zero => simpa [h₁] using hm
    | succ z ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc,pow_succ]
      have : 0 < 2^(y*2+z) := by positivity
      omega
  apply le_trans (omega_bound _ _ (by omega) (h₂ (k+K+1)))
  nlinarith

theorem decay (e d k : ℕ) (hk : 2*(e*d) ≤ k) :
    ((2:ℝ)^e)^d * (1/2:ℝ)^k ≤ (3/4:ℝ)^k := by
  have h : (2:ℝ)^(e*d) ≤ (3/2:ℝ)^k := by
    calc
      _ ≤ ((3/2:ℝ)^2)^(e*d) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := by rw [← pow_mul];exact pow_le_pow_right₀ (by norm_num) hk
  rw [← pow_mul]
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
  rw [← mul_pow];norm_num

theorem envelope_bound (I : Finset ℕ) (z : ℕ → ℤ) (d b K J k y e m : ℕ)
    (hd : top I z d) (hb : 2 ≤ b) (hj : 0 < J)
    (hy : K+1 ≤ y) (he : 4*y ≤ 2^e) (hk : K + 2*(e*d) ≤ J)
    (hm : m ≤ (2^y)^2)
    (hs : k+K+1 ≤ J → (m+(k+K+1)).primeFactors.card ≤ J) :
    |(form I z (m+(k+K+1)).primeFactors.card:ℝ)| * ((b:ℝ)⁻¹)^k ≤
      mass I z * (J:ℝ)^d * envelope d k := by
  have hm' : 0 ≤ mass I z := sum_nonneg fun _ _ => abs_nonneg _
  have hJ : (1:ℝ) ≤ J := by exact_mod_cast hj
  obtain ⟨hr,hr',_⟩ := PrimePowersLambert.base b hb
  by_cases h : k+K+1 ≤ J
  · refine mul_le_mul (form_bound _ _ _ _ _ hd.2.2 (by exact_mod_cast hs h) hJ) ?_
      (by positivity) (by positivity)
    unfold envelope
    exact (pow_le_pow_left₀ hr.le (by linarith : (b:ℝ)⁻¹ ≤ 3/4) k).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp)))
  have hi := (far_count y K m k hy hm).trans (Nat.mul_le_mul_right _ he)
  have hh := form_bound _ _ _ _ ((2:ℝ)^e*(k+1)) hd.2.2
    (by exact_mod_cast hi) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by simp))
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

end PrimeProducts
