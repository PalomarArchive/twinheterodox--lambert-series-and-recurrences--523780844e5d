module

public import RareRepeats.DyadicMove

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Path
open Trial

variable {d h : ℕ} {L : ℕ → Prop} {r x : ℝ}

theorem branches (s : ReadyFrom d L h) (hw : Irrational W) (hr : Rational r) (hr' : Live h r) :
    ∃ i j, i < j ∧ Branch (binaryPlan d L) h r i ∧ Branch (binaryPlan d L) h r j := by
  rcases Run.outcome hr' with ⟨a,ha⟩|⟨n,hn,hb⟩
  · obtain ⟨m,hm,hz⟩ := Stays.omitted ha hw hr ((edge h)^(d+1)+2*h+1)
    have hj : Jump d (edge h) m :=
      lt_of_lt_of_le (by omega : (edge h)^(d+1) < m) (Nat.le_self_pow s.2.1.ne' _)
    have hu : Amplitude (9*m/10) false 0 := ⟨le_rfl,by have := qp (2*(9*m/10));positivity,by simp⟩
    obtain ⟨i,j,ij,⟨zi,li,_⟩,zj,lj,_⟩ := (s.2.2 (9*m/10) (by omega)).2 false 0 hu
    exact ⟨i,j,ij,free_branch s (by omega) hj ha hz zi li,free_branch s (by omega) hj ha hz zj lj⟩
  obtain ⟨i,j,t,ij,ht,z,w⟩ := add_pair s hn hb
  exact ⟨i,j,ij,forced_branch s hn _ z ht,forced_branch s hn _ w ht⟩

theorem rational_rest (hx : Rational x) (s : State) :
    Rational (rest (binaryPlan d L) x s) := by
  apply (hx.sub (odd_prefix _ _).rational).sub
  unfold tab cost
  apply Finset.sum_induction _ Rational (fun _ _ => Rational.add) OddDen.zero.rational
  intro i hi
  have hi' := (mem_Ioc.mp hi).1.ne'
  simp only [take,binaryPlan,feeQ,hi',↓reduceIte]
  split
  · exact (show Rational (q i) from ⟨_,by positivity,Clears.dyadic i⟩).neg
  · exact OddDen.zero.rational

def Forks (P : Plan) (h : ℕ) (r : ℝ) :=
  {u : Bool → Move P h r // (u false).k < (u true).k}

def fork (hw : Irrational W) (hx : Rational x) (s : State) (v : Valid (binaryPlan d L) x s) :
    Forks (binaryPlan d L) s.h (rest (binaryPlan d L) x s) := Classical.choice (by
  obtain ⟨i,j,ij,⟨u,hu⟩,z,hz⟩ := branches v.1 hw (rational_rest hx s) v.2
  exact ⟨⟨fun c => if c then z else u,by simpa [hz,hu] using ij⟩⟩)

def binaryRule (d : ℕ) (L : ℕ → Prop) (hw : Irrational W) (hx : Rational x) :
    Rule (binaryPlan d L) x :=
  ⟨by simp [binaryPlan,feeQ],fun s v => (fork hw hx s v).val⟩

end Path
end RareRepeats
