module

public import RareRepeats.Run

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Run

variable {h t : ℕ} {r : ℝ}

theorem clear (hr : Live h r) (ht : h ≤ t)
    (ok : ∀ i, h ≤ i → i < t → ¬Bad (i+1) (rem h r i)) :
    Live t (r - cost (digit (bits h r)) h t) := by
  rw [←balance h r t ht]
  induction t, ht using Nat.le_induction with
  | base => rwa [initial h r h le_rfl]
  | succ i hi ih =>
    exact extend hi (ih fun j hj hj' => ok j hj (by omega)) (ok i hi (by omega))

theorem through (hr : Live h r) (ht : h ≤ t) :
    (∃ a, Live t (r - cost (digit a) h t)) ∨
    ∃ i, h ≤ i ∧ i < t ∧ Bad (i+1) (r - cost (digit (bits h r)) h i) := by
  by_cases e : ∃ i, h ≤ i ∧ i < t ∧ Bad (i+1) (rem h r i)
  · obtain ⟨i,hi,hit,hb⟩ := e
    exact .inr ⟨i,hi,hit,by rwa [← balance h r i hi]⟩
  exact .inl ⟨_,clear hr ht fun i hi hit hb => e ⟨i,hi,hit,hb⟩⟩

theorem outcome (hr : Live h r) :
    (∃ a, ∀ t, h ≤ t → Live t (r - cost (digit a) h t)) ∨
    ∃ i, h ≤ i ∧ Bad (i+1) (r - cost (digit (bits h r)) h i) := by
  by_cases e : ∃ i, h ≤ i ∧ Bad (i+1) (rem h r i)
  · obtain ⟨i,hi,hb⟩ := e
    exact .inr ⟨i,hi,by rwa [← balance h r i hi]⟩
  exact .inl ⟨_,fun t ht => clear hr ht fun i hi _ hb => e ⟨i,hi,hb⟩⟩

theorem overshoot {i : ℕ} (hi : h ≤ i) (a : ℕ → Bool)
    (hb : Bad (i+1) (r - cost (digit a) h i)) :
    ∃ f : ℕ → Bool, 0 ≤ cost (digit f) h (i+1) - r ∧
      cost (digit f) h (i+1) - r < 2*q (2*(i+1)) := by
  let f (j : ℕ) := if j = i+1 then true else a j
  have e : cost (digit f) h i = cost (digit a) h i :=
    cost_congr fun j _ hj => by simp [digit,f,show j ≠ i+1 by omega]
  have c : digit f (i+1) = w (i+1) := by simp [digit,f]
  refine ⟨f,?_⟩
  rw [cost_join _ hi (Nat.le_succ _),cost_one,e,c]
  have s := gs (Nat.succ_pos i)
  unfold g at s
  exact ⟨by linarith [hb.2],by linarith [hb.1]⟩

end Run

theorem cost_merge (a b : ℕ → Bool) {h k t : ℕ} (hk : h ≤ k) (kt : k ≤ t) :
    cost (digit (fun i => if i ≤ k then a i else b i)) h t =
      cost (digit a) h k + cost (digit b) k t := by
  rw [cost_join _ hk kt]
  exact congrArg₂ _ (cost_congr fun i _ hi => by simp [digit,hi])
    (cost_congr fun i hi _ => by simp [digit,not_le.mpr hi])

theorem cost_fill {h k t : ℕ} (hk : h ≤ k) (kt : k ≤ t) :
    cost (digit (fun i => decide (k < i))) h t = R k - R t := by
  rw [cost_join _ hk kt,← cost_w kt]
  have e : cost (digit fun i => decide (k < i)) h k = 0 :=
    sum_eq_zero fun i hi => by simp [digit,not_lt.mpr (mem_Ioc.mp hi).2]
  rw [e,zero_add]
  exact cost_congr fun i hi _ => by simp [digit,hi]

end RareRepeats
