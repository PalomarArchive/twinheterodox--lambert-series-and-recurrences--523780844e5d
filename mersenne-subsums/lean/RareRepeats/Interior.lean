module

public import RareRepeats.Outcome

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

def Inside (h : ℕ) (r : ℝ) := 0 < r ∧ r < R h

theorem Inside.live {h : ℕ} {r : ℝ} (e : Inside h r) : Live h r := ⟨e.1,e.2.le⟩

theorem widen {i : ℕ} {x : ℝ} (h : Inside i x) : Inside i (R i - x) :=
  ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩

def flip (a : ℕ → Bool) (i : ℕ) := !(a i)

theorem cost_flip (a : ℕ → Bool) {h t : ℕ} (ht : h ≤ t) :
    cost (digit (flip a)) h t = R h - R t - cost (digit a) h t := by
  rw [←cost_w ht]
  unfold cost
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [digit, flip]
  by_cases b : a i = true <;> simp [b,Bool.eq_false_iff.mpr]

theorem interior {h t : ℕ} {r : ℝ} (ht : h ≤ t) (hr : Inside h r) :
    (∃ a, Inside t (r - cost (digit a) h t)) ∨
    (∃ j, h < j ∧ j ≤ t ∧ ∃ a, 0 ≤ cost (digit a) h j - r ∧
      cost (digit a) h j - r < 2*q (2*j)) := by
  induction t, ht using Nat.le_induction with
  | base => exact .inl ⟨fun _ => false,by simpa⟩
  | succ i hi ih =>
    rcases ih with ⟨a,e⟩|⟨j,jh,ji,f,p,s⟩
    · let extend (v : Bool) (j : ℕ) := if j ≤ i then a j else v
      have c (v : Bool) : cost (digit (extend v)) h (i+1) =
          cost (digit a) h i + (if v then w (i+1) else 0) := by
        rw [show extend v = (fun j => if j ≤ i then a j else (fun _ => v) j) from rfl,
          cost_merge a (fun _ => v) hi (Nat.le_succ i),cost_one]
        rfl
      by_cases le : r - cost (digit a) h i < R (i+1)
      · left
        refine ⟨extend false,?_⟩
        simpa [c,Inside] using (show Inside (i+1) (r-cost (digit a) h i) from ⟨e.1,le⟩)
      by_cases gt : w (i+1) < r - cost (digit a) h i
      · left
        refine ⟨extend true,?_⟩
        simp only [c,↓reduceIte]
        exact ⟨by linarith,by linarith [e.2,splitR i]⟩
      right
      refine ⟨i+1,by omega,le_rfl,extend true,?_⟩
      simp only [c,↓reduceIte]
      have s := gs (Nat.succ_pos i)
      unfold g at s
      exact ⟨by linarith,by linarith⟩
    · exact .inr ⟨j,jh,by omega,f,p,s⟩

end RareRepeats
