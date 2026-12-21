module

public import RareRepeats.Drive

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Path
open Trial

def repeatPlan (d : ℕ) (L : ℕ → Prop) : Plan :=
  ⟨d,L,w,False,fun k t v => Jump d k t ∧ v = true⟩

variable {d h n k t : ℕ} {L : ℕ → Prop} {r x : ℝ}

theorem extra (s : ReadyFrom d L h) (hi : h ≤ n) (a : ℕ → Bool)
    (hb : RareRepeats.Bad (n+1) (r - cost (digit a) h n)) :
    Nonempty (Move (repeatPlan d L) h r) := by
  obtain ⟨k,t,b,hg,hk,hb',hr⟩ := force s (show h ≤ n+1 by omega) hb
  have h1 := s.1
  have h2 := hg.after
  have ht := hg.end' (by omega)
  let u (i : ℕ) := if i ≤ n then a i else if i ≤ n+1 then false else b i
  have he : cost (digit u) h t = cost (digit a) h n + cost (digit b) (n+1) t := by
    let v (i : ℕ) := if i ≤ n+1 then false else b i
    have hv : cost (digit v) n t = cost (digit b) (n+1) t := by
      unfold v
      rw [cost_merge (fun _ => false) b (by omega) (by omega),cost_one]
      simp [digit]
    exact (cost_merge a v hi (by omega)).trans (by rw [hv])
  have he' : u k = true := by simp [u,show ¬k ≤ n by omega,not_le.mpr hk,hb']
  refine ⟨⟨t,k,u,by omega,hg.grows.mono (by unfold edge;omega) le_rfl,
    Or.inr ⟨by omega,ht.le.trans (edge_ge _),hg.loc,hg.grows,he'⟩,?_⟩⟩
  rw [he,←sub_sub]
  exact hr.live

theorem repeat_step (s : ReadyFrom d L h) (hr : Live h r) :
    Nonempty (Move (repeatPlan d L) h r) := by
  rcases Run.outcome hr with ⟨a,ha⟩|⟨n,hn,hb⟩
  · let t := (edge h)^(d+1)+h+1
    have ht : h < t := by unfold t;omega
    have hg : Jump d (edge h) t :=
      lt_of_lt_of_le (by unfold t;omega : (edge h)^(d+1) < t) (Nat.le_self_pow s.2.1.ne' _)
    refine ⟨⟨t,0,a,ht,hg,Or.inl ⟨rfl,id⟩,?_⟩⟩
    simpa [repeatPlan,w] using ha t ht.le
  exact extra s hn _ hb

def repeatRule (d : ℕ) (L : ℕ → Prop) (x : ℝ) : Rule (repeatPlan d L) x :=
  ⟨by simp [repeatPlan,w],fun _ hs _ => Classical.choice (repeat_step hs.1 hs.2)⟩

end Path
end RareRepeats
