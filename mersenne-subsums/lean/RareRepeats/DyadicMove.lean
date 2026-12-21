module

public import RareRepeats.Successive

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Path
open Trial

def feeQ (i : ℕ) := if i = 0 then 0 else -q i
def binaryPlan (d : ℕ) (L : ℕ → Prop) : Plan := ⟨d,L,feeQ,True,fun _ _ _ => True⟩

variable {d h n k m t : ℕ} {L : ℕ → Prop} {r : ℝ}

def Branch (P : Plan) (h : ℕ) (r : ℝ) (k : ℕ) :=
  ∃ u : Move P h r, u.k = k

theorem forced_branch (s : ReadyFrom d L h) (hi : h ≤ n) (a : ℕ → Bool)
    (e : FixedGap d h k t L ∧
      ∃ b, Inside t (r - cost (digit a) h n - cost (digit b) n t + q k))
    (ht : n ≤ t) : Branch (binaryPlan d L) h r k := by
  obtain ⟨hg,b,hb⟩ := e
  have h1 := s.1
  have h2 := hg.after
  have ht' := hg.end' (by omega)
  let u (i : ℕ) := if i ≤ n then a i else b i
  refine ⟨⟨t,k,u,by omega,hg.grows.mono (by unfold edge;omega) le_rfl,
    Or.inr ⟨by omega,ht'.le.trans (edge_ge _),hg.loc,trivial⟩,?_⟩,rfl⟩
  unfold u
  rw [cost_merge a b hi ht,←sub_sub]
  simpa [binaryPlan,feeQ,show k ≠ 0 by omega] using hb.live

theorem free_branch (s : ReadyFrom d L h) (hm : 2*h ≤ m) (hj : Jump d (edge h) m)
    {a : ℕ → Bool} (ha : Stays a h r) (hz : a (m+1) = false)
    (hk : Window (9*m/10) k) (hl : L k) : Branch (binaryPlan d L) h r k := by
  have h1 := s.1
  unfold Window at hk
  refine ⟨⟨m,k,a,by omega,hj,Or.inr ⟨by omega,by unfold edge;omega,hl,trivial⟩,?_⟩,rfl⟩
  have hr := ha (m+1) (by omega)
  rw [cost_join _ (show h ≤ m by omega) (Nat.le_succ _),cost_one,
    show digit a (m+1) = 0 by simp [digit,hz],add_zero] at hr
  simp only [binaryPlan,feeQ,show k ≠ 0 by omega,↓reduceIte,sub_neg_eq_add]
  refine ⟨add_pos hr.1 (qp _),?_⟩
  rw [splitR m]
  linarith [hr.2,qm (show m+1 ≤ k by omega),wgt (Nat.succ_pos m)]

end Path
end RareRepeats
