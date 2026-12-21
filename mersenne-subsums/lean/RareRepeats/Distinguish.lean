module

public import RareRepeats.Fork

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Path

variable {P : Plan} {x : ℝ}

theorem Walk.first_le (w z : Walk P x) (hf : P.Full) (he : w.b = z.b)
    {n : ℕ} (hh : w.h n = z.h n) : w.k n ≤ z.k n := by
  by_contra! ht
  have hi := (z.mark (z.occurs hf n)).1
  rw [←hh] at hi
  have hy := z.yes (z.occurs hf n)
  rw [←he] at hy
  have := (w.interval hi (ht.le.trans (w.mark (w.occurs hf n)).2.1)).mp hy
  omega

theorem Rule.distinct (u : Rule P x) (hf : P.Full)
    (hs : ∀ s v, (u.go s v false).k < (u.go s v true).k)
    {s : State} (v : Valid P x s) : Function.Injective (fun c => (u.run v c).b) := by
  intro c c' he
  have aux (n : ℕ) (hh : u.drive v c n = u.drive v c' n) : c n = c' n := by
    let w := u.run v c
    let z := u.run v c'
    have hd : w.h n = z.h n := by simp only [w,z,Walk.h,run,hh]
    have hk := le_antisymm (w.first_le z hf he hd) (z.first_le w hf he.symm hd.symm)
    let key (e : {s // Valid P x s}) (b : Bool) := (u.go e.1 e.2 b).k
    change key (u.drive v c n) (c n) = key (u.drive v c' n) (c' n) at hk
    rw [hh] at hk
    unfold key at hk
    have h := hs _ (u.drive v c' n).2
    cases a : c n <;> cases b : c' n <;> first | rfl | rw [a,b] at hk;omega
  funext n
  apply aux
  induction n with
  | zero => simp only [drive]
  | succ n ih =>
    let nxt (e : {s // Valid P x s}) (b : Bool) : {s // Valid P x s} :=
      ⟨(u.go e.1 e.2 b).put e.1,(u.go e.1 e.2 b).valid e.2 u.zero⟩
    rw [drive,drive]
    exact congrArg₂ nxt ih (aux n ih)

end Path
end RareRepeats
