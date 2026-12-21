module

public import RareRepeats.FreeSign

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Path
open Trial
variable {x : ℝ} {d h : ℕ}

theorem signed_rest (hx : EvenDen x) (s : State) :
    EvenDen (rest (signedPlan d) x s) := by
  have he : tab (signedPlan d).charge s.b (edge s.h) = -partialSum s.b (edge s.h) := by
    rw [←cost_prefix,tab,cost,cost,←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hv : s.b i = true <;> simp [take,signedPlan,digit,hv]
  rw [rest,he]
  exact (hx.sub (odd_prefix s.a _)).sub (odd_prefix s.b _).neg

theorem signed_step (hw : Irrational W) (ho : ThinObstruction) (hx : EvenDen x)
    {s : State} (hv : Valid (signedPlan d) x s) :
    Nonempty (Move (signedPlan d) s.h (rest (signedPlan d) x s)) := by
  rcases Run.outcome hv.2 with ⟨a,ha⟩|⟨n,hn,hb⟩
  · exact free_sign hv.1 hw ho (signed_rest hx _) ha
  exact forced_sign hv.1 hn (signed_rest hx _) _ hb

def signedRule (d : ℕ) (hw : Irrational W) (ho : ThinObstruction) (hx : EvenDen x) :
    Rule (signedPlan d) x :=
  ⟨by simp [signedPlan,w],fun _ hv _ => Classical.choice (signed_step hw ho hx hv)⟩

namespace Walk
variable (v : Walk (signedPlan d) x)

theorem disjoint (c : v.Clear) (i) (hi : v.b i = true) : v.a i = false := by
  obtain ⟨n,rfl⟩ := v.index c hi
  have hp := v.occurs trivial n
  have hm : v.k n ≤ v.h (n+1) ∧ (v.step n).a (v.k n) = false := (v.mark hp).2.2.2
  exact (v.new_a hp hm.1).trans hm.2

theorem difference : x = subsum v.a - subsum v.b := by
  have he : Path.take (signedPlan d).charge v.b = fun i => -digit v.b i := by
    funext i
    change (if v.b i then -RareRepeats.w i else 0) = -(if v.b i then RareRepeats.w i else 0)
    split <;> simp
  have hu := v.limit (by simp [signedPlan,RareRepeats.w]) conv.neg
  rw [he,tsum_neg] at hu
  exact hu

theorem transcend (hx : Rational x) (c : v.Clear) :
    Translates (subsum v.a) ∧ Translates (subsum v.b) := by
  have hb : Translates (subsum v.b) := approximate weight_w conv (c _ (Nat.zero_le _))
    (v.infinitely trivial) (fun _ _ hi hj => v.spacing c hi hj) (v.desert trivial c)
  refine ⟨?_,hb⟩
  rw [show subsum v.a = x+subsum v.b by linarith [v.difference]]
  exact hb.shift hx
end Walk
end Path
end RareRepeats
