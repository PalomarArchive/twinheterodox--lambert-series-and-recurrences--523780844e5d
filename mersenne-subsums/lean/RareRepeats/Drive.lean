module

public import RareRepeats.SparsePath

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Path

structure Rule (P : Plan) (x : ℝ) where
  zero : P.charge 0 = 0
  go : ∀ s, Valid P x s → Bool → Move P s.h (rest P x s)

namespace Rule
variable {P : Plan} {x : ℝ} (u : Rule P x) {s : State} (v : Valid P x s)

include u v in
def drive (c : ℕ → Bool) : ℕ → {s // Valid P x s}
  | 0 => ⟨s,v⟩
  | n+1 =>
    let z := drive c n
    let m := u.go z.1 z.2 (c n)
    ⟨m.put z.1,m.valid z.2 u.zero⟩

include u v in
def run (c : ℕ → Bool) : Walk P x where
  u n := (u.drive v c n).1
  ok n := (u.drive v c n).2
  step n := u.go _ (u.drive v c n).2 (c n)
  next n := by simp only [drive]

theorem start (c) : (u.run v c).u 0 = s := by simp only [run,drive]

theorem clear (c) (h : ∀ i, s.b i = false) : (u.run v c).Clear := by
  intro i hi
  rw [(u.run v c).at_b hi,u.start]
  exact h i

theorem agree (c) (i) (hi : i ≤ s.h) : (u.run v c).a i = s.a i := by
  have hh : i ≤ (u.run v c).h 0 := by rw [Walk.h,u.start];exact hi
  rw [(u.run v c).at_a hh,u.start]

end Rule
end Path
end RareRepeats
