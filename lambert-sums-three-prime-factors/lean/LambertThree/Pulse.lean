module

public import LambertThree.Count

@[expose] public section
noncomputable section
namespace LambertThree
open PrimeProducts (envelope envelope_sum far_count decay)
open PrimePairs Finset

variable {K H b L M m y e : ℕ} {E : Set ℕ}

def budget (H : ℕ) := (H:ℝ)^3 * ∑' k, envelope 3 k

theorem decaying (h : Rank E) (hb : 2 ≤ b) (hH : 0 < H)
    (hy : K+1 ≤ y) (he : 4*y+1 ≤ 2^e) (hk : K + 6*e ≤ H) (hm : m ≤ (2^y)^2)
    (k : ℕ) (hs : k+K+1 ≤ H → count E (m+(k+K+1)) ≤ H^3) :
    (count E (m+(k+K+1)):ℝ) * ((b:ℝ)⁻¹)^k ≤ (H:ℝ)^3 * envelope 3 k := by
  have hJ : (1:ℝ) ≤ H := by exact_mod_cast hH
  obtain ⟨hr,hr',_⟩ := PrimePowersLambert.base b hb
  by_cases hl : k+K+1 ≤ H
  · refine mul_le_mul (by exact_mod_cast hs hl) ?_ (by positivity) (by positivity)
    unfold envelope
    exact (pow_le_pow_left₀ hr.le (by linarith : (b:ℝ)⁻¹ ≤ 3/4) k).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp)))
  have ht := far_count y K m k hy hm
  have hu := Nat.mul_le_mul_right (k+1) he
  rw [add_mul,one_mul] at hu
  have hi : (m+(k+K+1)).primeFactors.card+1 ≤ 2^e*(k+1) := by omega
  have hc := ((h.upper (by omega : m+(k+K+1) ≠ 0) (Subset.refl _)).trans
    (cost_bound ..)).trans (Nat.pow_le_pow_left hi 3)
  calc
    _ ≤ ((2:ℝ)^e*(k+1))^3 * (1/2:ℝ)^k :=
      mul_le_mul (by exact_mod_cast hc) (pow_le_pow_left₀ hr.le hr' k) (by positivity) (by positivity)
    _ = ((k:ℝ)+1)^3 * (((2:ℝ)^e)^3 * (1/2:ℝ)^k) := by ring
    _ ≤ envelope 3 k := mul_le_mul_of_nonneg_left (decay e 3 k (by omega)) (by positivity)
    _ ≤ _ := le_mul_of_one_le_left (by unfold envelope;positivity) (one_le_pow₀ hJ)

theorem pulse_upper (h : Rank E) (hb : 2 ≤ b) (hH : K < H)
    (hy : K+1 ≤ y) (he : 4*y+1 ≤ 2^e) (hk : K + 6*e ≤ H) (hm : m ≤ (2^y)^2)
    (A : ℕ) (hs : ∀ k, k+K+1 ≤ H → count E (m+(k+K+1)) ≤ (if k=0 then A else 0) + H^3)
    (L : ℕ) :
    late b L K E m ≤ (L:ℝ) * ((A:ℝ)+budget H) / b^(K+1) := by
  let f := fun k : ℕ => if k=0 then (A:ℝ) else 0
  let g := fun k => (H:ℝ)^3 * envelope 3 k
  let r := (b:ℝ)⁻¹
  have hpos : 0 < r := (PrimePowersLambert.base b hb).1
  have hf : Summable f := summable_of_ne_finset_zero (s:={0}) (by simp [f];intros;contradiction)
  have hg : Summable g := (envelope_sum 3).mul_left _
  have ha : ∀ k, term b E m (k+K) ≤ (f k+g k)*r^(K+1) := by
    intro k
    unfold term
    rw [show k+K+1=k+(K+1) by omega,pow_add,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hpos.le _)
    rw [← add_assoc k]
    by_cases hz : k=0
    · subst k
      simpa [f,g,envelope] using (show (count E (m+(0+K+1)):ℝ) ≤
        ((if (0:ℕ)=0 then A else 0 : ℕ):ℝ)+(H:ℝ)^3 by exact_mod_cast hs 0 (by omega))
    simp only [f,hz,ite_false,zero_add]
    exact decaying h hb (by omega) hy he hk hm k (fun ht => by simpa [hz] using hs k ht)
  have ht := (summable_nat_add_iff K).mpr (summable_tail b E hb m)
  refine (mul_le_mul_of_nonneg_left (ht.tsum_le_tsum ha ((hf.add hg).mul_right _))
    (Nat.cast_nonneg L)).trans_eq ?_
  rw [tsum_mul_right,hf.tsum_add hg]
  have hsum : ∑' i, f i = (A:ℝ) := tsum_ite_eq 0 (fun _ => (A:ℝ))
  have hgs : ∑' i, g i = budget H := tsum_mul_left
  rw [hsum,hgs,← mul_assoc,div_eq_mul_inv,← inv_pow]

end LambertThree
