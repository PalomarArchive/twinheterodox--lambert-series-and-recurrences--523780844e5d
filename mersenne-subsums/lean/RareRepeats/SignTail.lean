module

public import RareRepeats.InitialSigns

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

open RareRepeats.Path Trial Filter

def Difference (h : ℕ) (x : ℝ) :=
  ∃ a b, Apart a b ∧ (∀ i ≤ h, a i = false ∧ b i = false) ∧
    x = subsum a - subsum b ∧ Translates (subsum a) ∧ Translates (subsum b)

theorem positive_tail {d h : ℕ} {x : ℝ} (hw : Irrational W) (ho : ThinObstruction)
    (hs : ReadyFrom d (fun _ => True) h) (hx : EvenDen x) (hl : Live h x) :
    Difference h x := by
  let u := signedRule d hw ho hx
  have hv := empty_start (signedPlan d) hs hl
  let v := u.run hv emptyBits
  have hc : v.Clear := u.clear hv _ (fun _ => rfl)
  refine ⟨v.a,v.b,v.disjoint hc,?_,v.difference,v.transcend hx.1 hc⟩
  intro i hi
  refine ⟨u.agree hv _ i hi,hc i ?_⟩
  unfold v
  rw [Walk.h,u.start]
  exact hi.trans (edge_ge h)

theorem signed_tail {d h : ℕ} {x : ℝ} (hw : Irrational W) (ho : ThinObstruction)
    (hs : ReadyFrom d (fun _ => True) h) (hx : EvenDen x) (hl : |x| ≤ R h) :
    Difference h x := by
  rcases lt_or_gt_of_ne hx.nonzero with he|he
  · obtain ⟨a,b,hab,hm,ht,ha,hb⟩ :=
      positive_tail hw ho hs hx.neg ⟨neg_pos.mpr he,by linarith [(abs_le.mp hl).1]⟩
    exact ⟨b,a,hab.symm,fun i hi => (hm i hi).symm,by linarith,hb,ha⟩
  exact positive_tail hw ho hs hx ⟨he,(abs_le.mp hl).2⟩

def splice (h : ℕ) (a b : ℕ → Bool) (i : ℕ) := if i ≤ h then a i else b i

theorem splice_sum {h : ℕ} (a b : ℕ → Bool) (hb : ∀ i ≤ h, b i = false) :
    subsum (splice h a b) = partialSum a h + subsum b := by
  have ha : partialSum (splice h a b) h = partialSum a h := by
    rw [←cost_prefix,←cost_prefix]
    exact cost_congr fun i _ hi => by simp [digit,splice,hi]
  have he : partialSum b h = 0 :=
    sum_eq_zero fun i hi => by simp [digit,hb i (Nat.le_of_lt_succ (mem_range.mp hi))]
  have hu (c : ℕ → Bool) : subsum c = partialSum c h + ∑' i, digit c (i+(h+1)) :=
    ((summ c).sum_add_tsum_nat_add (h+1)).symm
  rw [hu,ha,hu b,he,zero_add]
  congr 1
  exact tsum_congr fun i => by simp [digit,splice,show ¬ i+(h+1) ≤ h by omega]

end RareRepeats
