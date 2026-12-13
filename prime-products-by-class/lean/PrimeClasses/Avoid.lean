module

public import PrimeClasses.Align

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
open PrimeProducts (residue_hits mean_outside outside)

theorem avoid_shift {α : Type} (F : Finset α) (m N W L : ℕ) (a : α → ℕ)
    (A : Finset ℕ) (hN : N = 2^m) (hs : ∀ i ∈ F, 0 < a i ∧ a i ≤ N)
    (hw : W ≤ N) (hl : 2*(F.card * (2*(m+2))) ≤ 2^L)
    (ha : 4*(F.card * A.card) ≤ N) (hp : ∀ p ∈ A, 4*(F.card * A.card) ≤ p) :
    ∃ j < N, ∀ i ∈ F, (outside W (a i + W*j)).card ≤ L ∧
      ∀ p ∈ A, p.Coprime W → ¬p ∣ a i + W*j := by
  let f := fun j i => 2^(outside W (a i+W*j)).card
  let bad := fun j i p => if Nat.Coprime p W ∧ p ∣ a i + W*j then 1 else 0
  let u := fun j => ∑ i ∈ F, f j i
  let v := fun j => ∑ i ∈ F, ∑ p ∈ A, bad j i p
  have hn : 0 < N := by rw [hN];positivity
  have hav : 2*(∑ j ∈ range N, u j) ≤ N*2^L := by
    unfold u
    rw [sum_comm]
    calc
      _ ≤ 2*∑ _i ∈ F, 2*((m+2)*N) := by
        apply Nat.mul_le_mul_left
        apply sum_le_sum
        intro i hi
        obtain ⟨h₁,h₂⟩ := hs i hi
        apply mean_outside _ _ _ _ hN
        intro j hj
        exact ⟨by omega,by rw [sq];nlinarith [Nat.mul_le_mul hw (show j+1 ≤ N from hj)]⟩
      _ = 2*(F.card * (2*(m+2))) * N := by rw [sum_const,smul_eq_mul]; ring
      _ ≤ _ := by rw [mul_comm N];exact Nat.mul_le_mul_right _ hl
  let D := 4*(F.card * A.card)
  have hv : 2*(∑ j ∈ range N, v j) ≤ N := by
    unfold v
    rw [sum_comm]
    have hm : (∑ i ∈ F, ∑ j ∈ range N, ∑ p ∈ A, bad j i p) ≤
        ∑ _i ∈ F, ∑ _p ∈ A, (N/D+1) := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_comm]
      refine sum_le_sum fun p h => ?_
      have hp' : 0 < D := by
        have := card_pos.mpr (show F.Nonempty from ⟨i,hi⟩)
        have := card_pos.mpr (show A.Nonempty from ⟨p,h⟩)
        unfold D
        positivity
      simpa only [bad,sum_boole,Nat.cast_id] using (residue_hits N W (a i) p).trans
        (Nat.add_le_add_right (Nat.div_le_div_left (hp p h) hp') 1)
    apply le_trans (Nat.mul_le_mul_left 2 hm)
    rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul]
    have hd := Nat.mul_div_le N D
    unfold D at *
    nlinarith
  have ht : (∑ j ∈ range N, (u j + 2^L*v j)) ≤ N*2^L := by
    rw [sum_add_distrib,← mul_sum]
    nlinarith [Nat.mul_le_mul_left (2^L) hv]
  by_contra! h
  suffices N*2^L < ∑ j ∈ range N, (u j + 2^L*v j) from (not_lt.mpr ht) this
  calc
    _ = ∑ _j ∈ range N, 2^L := by rw [sum_const,smul_eq_mul,card_range]
    _ < _ := by
      refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne') ?_
      intro j hj
      obtain ⟨i,hi,hj'⟩ := h j (mem_range.mp hj)
      have hu : f j i ≤ u j := single_le_sum (f := f j) (fun _ _ => Nat.zero_le _) hi
      by_cases hh : (outside W (a i+W*j)).card ≤ L
      · obtain ⟨p,hhp,hc,hd⟩ := hj' hh
        have h₁ : 1 ≤ v j := by
          have hb : bad j i p = 1 := ite_eq_left ⟨hc,hd⟩
          rw [← hb]
          exact (single_le_sum (f:=bad j i) (fun _ _ => Nat.zero_le _) hhp).trans
            (single_le_sum (f:=fun l => ∑ p ∈ A, bad j l p) (fun _ _ => Nat.zero_le _) hi)
        have hu' : 0 < u j := lt_of_lt_of_le (by unfold f;positivity) hu
        exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ h₁) (Nat.lt_add_of_pos_left hu')
      exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) (lt_of_not_ge hh)).trans_le hu).trans_le
        (Nat.le_add_right ..)
end PrimeClasses
