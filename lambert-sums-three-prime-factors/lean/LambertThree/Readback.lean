module

public import LambertThree.Pulse

@[expose] public section
noncomputable section
namespace LambertThree
open PrimePairs Finset

variable {b K H L M m y e : ℕ} {E : Set ℕ}

theorem readback (h : Rank E) (hb : 2 ≤ b) (hH : K < H)
    (hy : K+1 ≤ y) (he : 4*y+1 ≤ 2^e) (hk : K + 6*e ≤ H) (hm : m ≤ (2^y)^2)
    (hL : 0 < L) (hM : M = b^(K+1)/(2*L)) (hm' : 1 < M)
    (hbudget : budget H < (M:ℝ)/8) (x : Bool)
    (h1 : x = true → M ≤ count E (m+(K+1)) ∧ count E (m+(K+1)) ≤ M+M/8+H^3)
    (h0 : ∀ k, k+K+1 ≤ H → ¬(k=0 ∧ x=true) → count E (m+(k+K+1)) ≤ H^3) :
    |late b L K E m - (if x then 1/2 else 0)| < 1/4 := by
  have hlo : 2*(L:ℝ)*M ≤ (b:ℝ)^(K+1) := by
    exact_mod_cast (show 2*L*M ≤ b^(K+1) by rw [hM];exact Nat.mul_div_le ..)
  have hhi : (b:ℝ)^(K+1) < ((M:ℝ)+1)*(2*L) := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul (by omega : 0 < 2*L)).mp
      (show b^(K+1)/(2*L) < M+1 by omega))
  have hpos : 0 < (b:ℝ)^(K+1) := by positivity
  have hmr : (1:ℝ) < M := by exact_mod_cast hm'
  have hb' := mul_lt_mul_of_pos_left hbudget (show 0 < (L:ℝ) by positivity)
  have ha : (L:ℝ) < (L:ℝ)*M := lt_mul_of_one_lt_right (by positivity) hmr
  rw [abs_lt]
  cases x
  · have hu := pulse_upper h hb hH hy he hk hm 0 (by simpa using h0) L
    have hn : 0 ≤ late b L K E m := by
      apply mul_nonneg (by positivity)
      exact tsum_nonneg fun _ => by unfold term;positivity
    simp only [Bool.false_eq_true,ite_false,Nat.cast_zero,zero_add,sub_zero] at hu ⊢
    exact ⟨by linarith, hu.trans_lt ((div_lt_iff₀ hpos).mpr (by linarith))⟩
  obtain ⟨hlo',hhi'⟩ := h1 rfl
  have hu := pulse_upper h hb hH hy he hk hm (M+M/8) (by
    intro k ht
    by_cases hz : k=0
    · simpa [hz] using hhi'
    simpa [hz] using h0 k ht (by simp [hz])) L
  have hd : ((M/8:ℕ):ℝ)*8 ≤ M := by
    exact_mod_cast (show M/8*8 ≤ M by rw [mul_comm];exact Nat.mul_div_le ..)
  have hd' := mul_le_mul_of_nonneg_left hd (show 0 ≤ (L:ℝ) by positivity)
  have hu' : late b L K E m < 3/4 := hu.trans_lt ((div_lt_iff₀ hpos).mpr (by
    rw [Nat.cast_add];linarith))
  have hl' : 1/4 < late b L K E m := lt_of_lt_of_le
    ((lt_div_iff₀ hpos).mpr (by linarith)) (pulse_lower hb hlo' L)
  simp only [ite_true]
  constructor <;> linarith

end LambertThree
