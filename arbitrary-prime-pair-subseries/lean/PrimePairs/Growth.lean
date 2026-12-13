module

public import PrimePairs.Width

@[expose] public section
noncomputable section
namespace PrimePairs
open PrimeProducts (polynomial_nat polynomial_small envelope)
open scoped Classical

variable {K H Z b C : ℕ}

theorem compression_limit (b : ℕ) : ∃ t, ∀ k ≥ t, 2*b*k^2*3^k < 4^k := by
  obtain ⟨t,ht⟩ := polynomial_small 2 (2*b) (3/4) (by norm_num) (by norm_num)
  refine ⟨t,fun k hk => ?_⟩
  have hu := ht k hk
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hu
  exact_mod_cast hu

theorem upper_M (hk : 256 ≤ K) (hb : 2*b ≤ K) (hz : 0 < Z) :
    2*(b^(K+1)/(2*Z)) < 2^(K^2) := by
  have hu : 2*(b^(K+1)/(2*Z)) ≤ b^(K+1) :=
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2*Z)).trans (Nat.mul_div_le ..)
  have h := Nat.pow_le_pow_left ((Nat.lt_two_pow_self (n:=b)).le) (K+1)
  rw [← pow_mul] at h
  exact (hu.trans h).trans_lt (Nat.pow_lt_pow_right (by decide) (by nlinarith))

theorem large_M (hb : 2 ≤ b) (hz : 0 < Z) (C : ℕ) :
    ∃ t, ∀ k ≥ t, C*k^30 < b^(k+1)/(2*Z) := by
  obtain ⟨t,ht⟩ := polynomial_nat 30 ((C+1)*(2*Z))
  refine ⟨t+1,?_⟩
  intro k hk
  have hp : 0 < k^30 := pow_pos (by omega) _
  have hd := (ht k (by omega)).trans ((Nat.pow_le_pow_left hb k).trans
    (Nat.pow_le_pow_right (by omega : 0 < b) (by omega : k ≤ k+1)))
  change C*k^30+1 ≤ _
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 2*Z)]
  exact le_trans (Nat.mul_le_mul_right _ (show C*k^30+1 ≤ (C+1)*k^30 by
    rw [add_mul,one_mul];omega)) (by rw [mul_right_comm];exact hd)

theorem quantitative (hb : 2 ≤ b) (hz : 0 < Z) :
    ∃ t : ℕ, ∀ k ≥ t, let H : ℕ := k^15
                  let R : ℕ := 16*(H+1)
                  let M : ℕ := b^(k+1)/(2*Z)
                  (16*R+5)^2 < M ∧ budget H < (M:ℝ)/8 := by
  obtain ⟨c,hc⟩ := exists_nat_gt (8 * ∑' k, envelope 2 k)
  obtain ⟨t,ht⟩ := large_M hb hz (c+517^2)
  refine ⟨t+1,?_⟩
  intro k hk
  have hm := ht k (by omega)
  have hp : 0 < k := by omega
  have hh : 0 < k^15 := pow_pos hp _
  dsimp only
  constructor
  · refine lt_of_le_of_lt ?_ hm
    refine (Nat.pow_le_pow_left (show 16*(16*(k^15+1))+5 ≤ 517*k^15 by omega) 2).trans ?_
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hu : c*k^30 < b^(k+1)/(2*Z) :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans_lt hm
  have hr : (c:ℝ)*(k:ℝ)^30 < (↑(b^(k+1)/(2*Z):ℕ):ℝ) := by exact_mod_cast hu
  unfold budget
  rw [Nat.cast_pow,← pow_mul,lt_div_iff₀ (by norm_num : (0:ℝ) < 8)]
  exact lt_trans (by
    rw [mul_comm _ (8:ℝ),← mul_assoc,mul_comm (8:ℝ),mul_assoc,mul_comm (c:ℝ)]
    exact mul_lt_mul_of_pos_left hc (by positivity)) hr

end PrimePairs
