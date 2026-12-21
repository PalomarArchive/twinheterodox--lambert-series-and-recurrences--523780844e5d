module

public import RareRepeats.Trial

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial

def bit (e : Bool) (k : ℕ) : ℝ := if e then 0 else q k

structure Failed (N k j : ℕ) (e : Bool) (α : ℝ) (f : ℕ → ℕ) : Prop where
  window : Window N k
  past : start N < j
  low : ∀ i, i ≤ N → f i = 0
  high : ∀ i, j < i → f i = 0
  first : ∀ i, N < i → i < k → f i = 1
  mark : f k = if e then 2 else 1
  next : ∀ i, k < i → i ≤ start N → f i = 0
  small : ∀ i, i ≠ k → f i ≤ 1
  cap : ∀ i, f i ≤ 2
  lower : R N + α ≤ value f j + bit e k
  upper : value f j + bit e k - (R N + α) < 2*q (2*j)

variable {N k t : ℕ} {α : ℝ} {e : Bool}

theorem failed (hn : 40 ≤ N) (hk : Window N k) (ha : Amplitude N e α)
    (ht : start N ≤ t) (bad : ¬ Good N t e α k) :
    ∃ j ≤ t, ∃ f, Failed N k j e α f := by
  rcases interior ht (safe hn hk ha) with h | ⟨j,hj,jt,a,l,u⟩
  · exact (bad h).elim
  have nk : N < k := by unfold Window at hk; omega
  have ks : k ≤ start N := by unfold Window at hk; unfold start; omega
  have H := measured (e := e) hn hk hj.le a
  have E : value (coeff N k j e a) j + bit e k - (R N + α) =
      cost (digit a) (start N) j - balance e α k := by
    rw [H]
    unfold bit balance fee
    split <;> ring
  refine ⟨j,jt,coeff N k j e a,hk,hj,?_,?_,?_,?_,?_,?_,?_,?_,by rwa [E]⟩
  · intro i hi
    simp [coeff,not_lt.mpr hi,show ¬ start N < i by omega]
  · intro i hi
    simp [coeff,not_le.mpr hi,show ¬ i ≤ k by omega]
  · intro i hi hi'
    simp [coeff,hi,hi'.le,hi'.ne]
  · cases e <;> simp [coeff,nk]
  · intro i hi hi'
    simp [coeff,not_le.mpr hi,not_lt.mpr hi']
  · intro i hi
    simp [coeff,hi]
    split_ifs <;> omega
  · intro i
    unfold coeff
    split_ifs <;> omega
  · linarith

end Trial
end RareRepeats
