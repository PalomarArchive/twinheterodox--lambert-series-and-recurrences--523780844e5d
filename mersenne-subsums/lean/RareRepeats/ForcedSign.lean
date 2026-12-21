module

public import RareRepeats.MassWindow

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Path
open Trial

def signedPlan (d : ℕ) : Plan := ⟨d,fun _ => True,fun i => -w i,True,
  fun k t v => k ≤ t ∧ v = false⟩

variable {d h n : ℕ} {r : ℝ}

theorem forced_sign (s : ReadyFrom d (fun _ => True) h) (hi : h ≤ n) (hr : EvenDen r)
    (a : ℕ → Bool) (hb : RareRepeats.Bad (n+1) (r - cost (digit a) h n)) :
    Nonempty (Move (signedPlan d) h r) := by
  let y := R n - (r - cost (digit a) h n)
  have hy : RareRepeats.Bad (n+1) y := by
    have hz := (hr.sub (odd_cost a h n)).ne (OddDen.term (Nat.succ_pos n))
    unfold y
    exact ⟨by linarith [splitR n,lt_of_le_of_ne hb.2 hz],by linarith [splitR n,hb.1]⟩
  obtain ⟨k,t,b,hg,hk,hb',hu⟩ := force s (by omega : h ≤ n+1) hy
  have h1 := s.1
  have h2 := hg.after
  have ht := hg.end' (by omega)
  let v (i : ℕ) := if i ≤ n+1 then true else flip b i
  let u (i : ℕ) := if i ≤ n then a i else v i
  have he : cost (digit u) h t = cost (digit a) h n + (R n - R t - cost (digit b) (n+1) t) := by
    unfold u
    rw [cost_merge a v hi (by omega)]
    unfold v
    rw [cost_merge (fun _ => true) (flip b) (by omega) (by omega),cost_one,cost_flip b (by omega),
      show digit (fun _ => true) (n+1) = w (n+1) by rfl,splitR n]
    ring
  have he' : u k = false := by simp [u,v,show ¬k ≤ n by omega,not_le.mpr hk,flip,hb']
  refine ⟨⟨t,k,u,by omega,hg.grows.mono (by unfold edge;omega) le_rfl,
    Or.inr ⟨by omega,ht.le.trans (edge_ge _),trivial,ht.le,he'⟩,?_⟩⟩
  rw [he]
  convert (widen hu).live using 1
  simp only [signedPlan,y]
  ring
end Path
end RareRepeats
