module

public import PrimeProducts.DivisorMean

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

theorem choose_shift {ι : Type} (F : Finset ι) (m N W L : ℕ) (a : ι → ℕ)
    (hN : N = 2^m) (hs : ∀ i ∈ F, 0 < a i ∧ a i ≤ N)
    (hw : W ≤ N) (hl : F.card * (2*(m+2)) ≤ 2^L) :
    ∃ j < N, ∀ i ∈ F, (outside W (a i + W*j)).card ≤ L := by
  let f := fun j i => 2^(outside W (a i+W*j)).card
  have hn : 0 < N := by rw [hN];positivity
  have hav : (∑ j ∈ range N, ∑ i ∈ F, f j i) ≤ N*2^L := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ F, 2*((m+2)*N) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨h₁,h₂⟩ := hs i hi
        apply mean_outside _ _ _ _ hN
        intro j hj
        exact ⟨by omega,by rw [sq];nlinarith [Nat.mul_le_mul hw (show j+1 ≤ N from hj)]⟩
      _ = F.card * (2*(m+2)) * N := by rw [sum_const,smul_eq_mul]; ring
      _ ≤ _ := by rw [mul_comm N];exact Nat.mul_le_mul_right _ hl
  by_contra! h
  suffices N*2^L < ∑ j ∈ range N, ∑ i ∈ F, f j i from (not_lt.mpr hav) this
  calc
    _ = ∑ _j ∈ range N, 2^L := by rw [sum_const,smul_eq_mul,card_range]
    _ < _ := by
      refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne') ?_
      intro j hj
      obtain ⟨i,hi,hj'⟩ := h j (mem_range.mp hj)
      exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hj').trans_le
        (single_le_sum (f := f j) (fun _ _ => Nat.zero_le _) hi)

theorem prime_split (W n : ℕ) (hW : W ≠ 0) :
    n.primeFactors.card = (outside W n).card + (n.primeFactors ∩ W.primeFactors).card := by
  have h : n.primeFactors ∩ W.primeFactors =
      n.primeFactors.filter (fun p => ¬ ¬ p ∣ W) := by
    ext p
    simp only [mem_inter,Nat.mem_primeFactors,mem_filter,not_not]
    tauto
  rw [h, outside, card_filter_add_card_filter_not]

end PrimeProducts
