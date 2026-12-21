module

public import RareRepeats.SignedWalk

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

def Apart (a b : ℕ → Bool) := ∀ i, b i = true → a i = false

theorem Apart.symm {a b : ℕ → Bool} (ha : Apart a b) : Apart b a := by
  intro i hi
  by_contra! hn
  have := ha i (by simpa using hn)
  simp [hi] at this

theorem local_sign {r : ℝ} {i : ℕ} (hr : |r| ≤ R i) :
    ∃ u v : Bool, (v = true → u = false) ∧
      |r - ((if u then w (i+1) else 0)-(if v then w (i+1) else 0))| ≤ R (i+1) := by
  rw [abs_le,splitR] at hr
  have h : w (i+1) < 2*R (i+1) := by linarith [wq (Nat.succ_pos i),rgt (i+1)]
  by_cases hi : R (i+1) < r
  · refine ⟨true,false,by simp,?_⟩
    simp only [↓reduceIte,Bool.false_eq_true,sub_zero,abs_le]
    constructor <;> linarith
  by_cases hl : r < -R (i+1)
  · refine ⟨false,true,by simp,?_⟩
    simp only [↓reduceIte,Bool.false_eq_true,zero_sub,abs_le]
    constructor <;> linarith
  exact ⟨false,false,by simp,by simpa [abs_le] using And.intro (le_of_not_gt hl) (le_of_not_gt hi)⟩

theorem initial_signs {x : ℝ} (hx : |x| ≤ W) (h : ℕ) :
    ∃ a b : ℕ → Bool, Apart a b ∧ |x - (partialSum a h - partialSum b h)| ≤ R h := by
  induction h with
  | zero => exact ⟨emptyBits,emptyBits,fun _ _ => rfl,by simpa [zeroP,W_eq] using hx⟩
  | succ h ih =>
    obtain ⟨a,b,hab,he⟩ := ih
    obtain ⟨u,v,hu,hv⟩ := local_sign he
    let put (c : ℕ → Bool) (z : Bool) (i : ℕ) := if i = h+1 then z else c i
    have hs (c : ℕ → Bool) (z : Bool) : partialSum (put c z) (h+1) =
        partialSum c h + (if z then w (h+1) else 0) := by
      rw [nextP,←cost_prefix,←cost_prefix]
      refine congrArg₂ _ (cost_congr fun i _ hi => ?_) ?_
      · simp [digit,put,show i ≠ h+1 by omega]
      · simp [digit,put]
    refine ⟨put a u,put b v,?_,?_⟩
    · intro i
      by_cases hi : i = h+1
      · simpa [put,hi] using hu
      simpa [put,hi] using hab i
    rw [hs,hs,show x - (partialSum a h + (if u then w (h+1) else 0) -
        (partialSum b h + (if v then w (h+1) else 0))) =
        x - (partialSum a h - partialSum b h) -
        ((if u then w (h+1) else 0) - (if v then w (h+1) else 0)) by ring]
    exact hv

end RareRepeats
