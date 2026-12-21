module

public import RareRepeats.LimitPath

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Path.Walk
open Filter
variable {P : Plan} {x : ℝ} (w : Walk P x) {n i : ℕ}

theorem mark (hn : w.k n ≠ 0) :
    edge (w.h n) < w.k n ∧ w.k n ≤ edge (w.h (n+1)) ∧
      P.L (w.k n) ∧ P.test (w.k n) (w.h (n+1)) ((w.step n).a (w.k n)) := by
  rw [w.next_h]
  exact (w.step n).after (w.initial n) hn

theorem reaches (n : ℕ) : Jump P.d (edge (w.h n)) (w.h (n+1)) := by
  rw [w.next_h]
  exact (w.step n).grows

theorem new_a (hn : w.k n ≠ 0) (hi : w.k n ≤ w.h (n+1)) :
    w.a (w.k n) = (w.step n).a (w.k n) := by
  have hl : (w.u n).h < w.k n := (edge_ge _).trans_lt (w.mark hn).1
  rw [w.at_a hi,w.next]
  simp [Move.put,not_le.mpr hl]

theorem interval (hl : edge (w.h n) < i) (hu : i ≤ edge (w.h (n+1))) :
    w.b i = true ↔ i = w.k n := by
  change edge (w.u n).h < i at hl
  rw [w.at_b hu,w.next]
  simp [Move.put,not_le.mpr hl,k]

theorem yes (hn : w.k n ≠ 0) : w.b (w.k n) = true :=
  (w.interval (w.mark hn).1 (w.mark hn).2.1).mpr rfl

theorem find (hl : edge (w.h 0) < i) (hb : w.b i = true) : ∃ n, w.k n = i := by
  have he : ∃ n, i ≤ edge (w.h n) := ⟨i,(w.bound i).trans (edge_ge _)⟩
  let n := Nat.find he
  have hi : i ≤ edge (w.h n) := Nat.find_spec he
  have hn : n ≠ 0 := by intro hz;rw [hz] at hi;omega
  have h0 : edge (w.h (n-1)) < i :=
    lt_of_not_ge fun h => (show n-1 < n by omega).not_ge (Nat.find_min' he h)
  refine ⟨n-1,((w.interval h0 ?_).mp hb).symm⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]

theorem occurs (hf : P.Full) (n) : w.k n ≠ 0 := by
  rcases (w.step n).mark with h|h
  · exact False.elim (h.2 hf)
  have : 120*w.h n ≤ 100*w.k n := h.1
  have := w.initial n
  omega

theorem infinitely (hf : P.Full) : ∀ l, ∃ i, l < i ∧ w.b i = true :=
  fun l => ⟨_,((w.bound l).trans (edge_ge _)).trans_lt (w.mark (w.occurs hf l)).1,
    w.yes (w.occurs hf l)⟩

end Path.Walk
end RareRepeats
