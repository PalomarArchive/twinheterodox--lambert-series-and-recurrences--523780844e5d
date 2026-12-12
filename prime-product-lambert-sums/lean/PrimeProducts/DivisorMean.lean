module

public import PrimeProducts.Divisor

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

theorem harmonic (m N : ℕ) : (∑ i ∈ range (2^m), N / (i+1)) ≤ (m+1)*N := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,mul_two,sum_range_add,Nat.succ_mul]
    refine Nat.add_le_add ih ?_
    calc
      _ ≤ ∑ _i ∈ range (2^m), N / 2^m := by
        apply sum_le_sum
        intro i _
        exact Nat.div_le_div_left (by omega) (by positivity)
      _ ≤ _ := by rw [sum_const,card_range,smul_eq_mul]; exact Nat.mul_div_le _ _

theorem residue_hits (N W a d : ℕ) :
    ((range N).filter fun j => d.Coprime W ∧ d ∣ a+W*j).card ≤ N/d+1 := by
  rw [← card_range (N/d+1)]
  apply card_le_card_of_injOn fun j => j/d
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
  intro i hi j hj h
  obtain ⟨_,hc,h₁⟩ := mem_filter.mp hi
  have h₂ := (mem_filter.mp hj).2.2
  have h₃ : a + W*i ≡ a + W*j [MOD d] :=
    (Nat.modEq_zero_iff_dvd.mpr h₁).trans (Nat.modEq_zero_iff_dvd.mpr h₂).symm
  have he := Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) h₃)
  change i / d = j / d at h
  change i % d = j % d at he
  rw [← Nat.mod_add_div i d,← Nat.mod_add_div j d,he,h]

theorem mean_outside (m N W a : ℕ) (hN : N = 2^m)
    (hs : ∀ j < N, 0 < a+W*j ∧ a+W*j ≤ N^2) :
    (∑ j ∈ range N, 2^(outside W (a+W*j)).card) ≤ 2*((m+2)*N) := by
  calc
    _ ≤ ∑ j ∈ range N, 2*(small N W (a+W*j)).card := by
      apply sum_le_sum
      intro j hj
      exact small_cover _ _ _ (hs j (mem_range.mp hj)).1 (hs j (mem_range.mp hj)).2
    _ ≤ _ := by
      rw [← mul_sum]
      apply Nat.mul_le_mul_left
      simp only [small,card_eq_sum_ones,sum_filter]
      rw [sum_comm]
      calc
        _ ≤ ∑ i ∈ range N, (N/(i+1)+1) := by
          refine sum_le_sum fun i hi => ?_
          simpa only [sum_boole,Nat.cast_id] using residue_hits N W a (i+1)
        _ ≤ _ := by
          rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,Nat.succ_mul]
          apply Nat.add_le_add_right
          simpa only [← hN] using harmonic m N

end PrimeProducts
