module

public import RareRepeats.Represent
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

def Desert (b : ℕ → Bool) :=
  ∀ M T : ℕ, ∃ i ≥ T, b i = true ∧ ∀ j, i < j → j ≤ M*i → b j = false

namespace Path.Walk
variable {P : Plan} {x : ℝ} (w : Walk P x)

theorem desert (hf : P.Full) (c : w.Clear) : Desert w.b := by
  intro M T
  have hs : StrictMono w.k := fun i j h => (w.ordered (w.occurs hf i) (w.occurs hf j) h).2
  have aux (n : ℕ) (hn : T ≤ n) (hu : M*w.k n < w.k (n+1)) :
      ∃ i ≥ T, w.b i = true ∧ ∀ j, i < j → j ≤ M*i → w.b j = false := by
    refine ⟨_,hn.trans (hs.id_le n),w.yes (w.occurs hf n),?_⟩
    intro j hj hm
    by_contra! ht
    obtain ⟨l,rfl⟩ := w.index c (by simpa using ht : w.b j = true)
    have hl : n+1 ≤ l := hs.lt_iff_lt.mp hj
    exact (hm.not_gt (hu.trans_le (hs.monotone hl)))
  let n := T + (M*M)^P.d + 1
  have hn : T ≤ n := by unfold n;omega
  by_cases h : M*w.k n < w.k (n+1)
  · exact aux n hn h
  apply aux (n+1) (by omega)
  have h2 : Jump P.d (w.k n) (w.k (n+2)) :=
    (w.reaches (n+1)).mono (w.mark (w.occurs hf n)).2.1
      ((edge_ge _).trans (w.mark (w.occurs hf (n+2))).1.le)
  have h3 : (M*M)^P.d < w.k n :=
    lt_of_lt_of_le (by change (M*M)^P.d < n;unfold n;omega) (hs.id_le n)
  by_contra! hu
  have he := hu.trans (Nat.mul_le_mul_left M (le_of_not_gt h))
  rw [←mul_assoc] at he
  have hz := lt_of_lt_of_le h2 (Nat.pow_le_pow_left he P.d)
  rw [pow_succ,mul_pow,mul_comm (w.k n ^ P.d)] at hz
  exact hz.not_ge (Nat.mul_le_mul_right _ h3.le)
end Path.Walk
end RareRepeats
