module

public import RareRepeats.Labels

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial.Early
open Filter

theorem squared (m : ℕ) (hm : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [pow_succ (2:ℕ) m]
    nlinarith

theorem eventual (C : ℕ) :
    ∃ B, ∀ᶠ N : ℕ in atTop, ∀ (e : Bool) (α : ℝ) (s : Finset ℕ),
      (∀ k ∈ s, ¬ Late N C e α k) → s.card ≤ B := by
  let A := 200*(C+1)
  have ha : 0 < A := by unfold A; omega
  refine ⟨Fintype.card (Label A C), ?_⟩
  filter_upwards [eventually_ge_atTop ((8*C*A+4)*A)] with N hn e α s hs
  let M := N/A
  have hm : 8*C*A+4 ≤ M := (Nat.le_div_iff_mul_le ha).mpr hn
  have m : 1 ≤ M := by omega
  have nm : N ≤ 2*A*M := by
    have h : N < A*(M+1) := Nat.lt_mul_div_succ _ ha
    have := Nat.mul_le_mul_left A (show M+1 ≤ 2*M by omega)
    rw [←mul_assoc,mul_comm A 2] at this
    exact h.le.trans this
  have size : 2*(2*(C*N))+2 ≤ 2^M := by
    apply le_trans _ (squared M (by omega))
    nlinarith [Nat.mul_le_mul_left C nm,Nat.mul_le_mul_right M hm]
  choose! b hb using fun k hk => exists_label (A:=A) rfl m
    (Nat.div_mul_le_self N A) nm (hs k hk)
  rw [←Fintype.card_coe]
  apply Fintype.card_le_of_injective (fun k : s => b k.val)
  intro i j he
  have hi := hb i i.property
  have hj := hb j j.property
  change b i.val = b j.val at he
  rw [he] at hi
  exact Subtype.ext (le_antisymm (unique_order m size hj hi) (unique_order m size hi hj))

end Trial.Early
end RareRepeats
