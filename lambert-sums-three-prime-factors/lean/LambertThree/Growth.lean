module

public import LambertThree.Width

@[expose] public section
noncomputable section
namespace LambertThree
open PrimePairs
open PrimeProducts (polynomial_nat polynomial_small envelope)
open scoped Classical

variable {K H Z b C : ℕ}

theorem compression_eventual (b : ℕ) : ∃ t, ∀ k ≥ t, 3*b*k^2*3^k < 4^k := by
  obtain ⟨t,ht⟩ := polynomial_small 2 (3*b) (3/4) (by norm_num) (by norm_num)
  refine ⟨t,fun k hk => ?_⟩
  have hu := ht k hk
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hu
  exact_mod_cast hu

theorem quotient_upper (hk : 256 ≤ K) (hb : 2*b ≤ K) (_hz : 0 < Z) :
    3*(b^(K+1)/(2*Z)) < 2^(K^2) := by
  have hu : 3*(b^(K+1)/(2*Z)) ≤ 4*b^(K+1) :=
    Nat.mul_le_mul (by decide) (Nat.div_le_self ..)
  have h := Nat.pow_le_pow_left ((Nat.lt_two_pow_self (n:=b)).le) (K+1)
  rw [← pow_mul] at h
  have hh := hu.trans (Nat.mul_le_mul_left 4 h)
  rw [show (4:ℕ) = 2^2 by rfl,← pow_add] at hh
  exact hh.trans_lt (Nat.pow_lt_pow_right (by decide) (by nlinarith))

theorem pulse_large (hb : 2 ≤ b) (hz : 0 < Z) (C : ℕ) :
    ∃ t, ∀ k ≥ t, C*k^120 < b^(k+1)/(2*Z) := by
  obtain ⟨t,ht⟩ := polynomial_nat 120 ((C+1)*(2*Z))
  refine ⟨t+1,?_⟩
  intro k hk
  have hp : 0 < k^120 := pow_pos (by omega) _
  have hd := (ht k (by omega)).trans ((Nat.pow_le_pow_left hb k).trans
    (Nat.pow_le_pow_right (by omega : 0 < b) (by omega : k ≤ k+1)))
  change C*k^120+1 ≤ _
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 2*Z)]
  exact le_trans (Nat.mul_le_mul_right _ (show C*k^120+1 ≤ (C+1)*k^120 by
    rw [add_mul,one_mul];omega)) (by rw [mul_right_comm];exact hd)

theorem thresholds (hb : 2 ≤ b) (hz : 0 < Z) :
    ∃ t : ℕ, ∀ k ≥ t, let H : ℕ := k^40
                  let M : ℕ := b^(k+1)/(2*Z)
                  (8192*k^32+64)^3 < M ∧ budget H < (M:ℝ)/8 := by
  obtain ⟨c,hc⟩ := exists_nat_gt (8 * ∑' k, envelope 3 k)
  obtain ⟨t,ht⟩ := pulse_large hb hz (c+8256^3)
  refine ⟨t+1,?_⟩
  intro k hk
  have hm := ht k (by omega)
  have hp : 0 < k := by omega
  have hh : 0 < k^32 := pow_pos hp _
  dsimp only
  constructor
  · refine lt_of_le_of_lt ?_ hm
    refine (Nat.pow_le_pow_left (show 8192*k^32+64 ≤ 8256*k^32 by omega) 3).trans ?_
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul (Nat.le_add_left ..) (powers hp (by decide))
  have hu : c*k^120 < b^(k+1)/(2*Z) :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans_lt hm
  have hr : (c:ℝ)*(k:ℝ)^120 < (↑(b^(k+1)/(2*Z):ℕ):ℝ) := by exact_mod_cast hu
  unfold budget
  rw [Nat.cast_pow,← pow_mul,lt_div_iff₀ (by norm_num : (0:ℝ) < 8)]
  exact lt_trans (by
    rw [mul_comm _ (8:ℝ),← mul_assoc,mul_comm (8:ℝ),mul_assoc,mul_comm (c:ℝ)]
    exact mul_lt_mul_of_pos_left hc (by positivity)) hr

end LambertThree
