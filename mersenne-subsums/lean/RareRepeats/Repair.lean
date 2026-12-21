module

public import RareRepeats.Available

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
variable {d h t n k : ℕ} {L : ℕ → Prop} {r : ℝ}

def ReadyFrom (d : ℕ) (L : ℕ → Prop) (h : ℕ) :=
  40 ≤ h ∧ 0 < d ∧ ∀ N ≥ h, Available d N L

theorem ReadyFrom.later (s : ReadyFrom d L h) (ht : h ≤ t) : ReadyFrom d L t :=
  ⟨s.1.trans ht,s.2.1,fun N hn => s.2.2 N (ht.trans hn)⟩

structure FixedGap (d h k t : ℕ) (L : ℕ → Prop) : Prop where
  loc : L k
  after : 122*h ≤ 100*k
  grows : Jump d k t

theorem FixedGap.after' (s : FixedGap d h k t L) (hh : 0 < h) : h < k := by
  have := s.after
  omega

theorem FixedGap.end' (s : FixedGap d h k t L) (hh : 0 < h) : k < t :=
  s.grows.gap (by have := s.after' hh;omega)

variable {N : ℕ}

theorem repair (hn : n < k) (hk : k ≤ start N) (ht : start N ≤ t)
    (g : Good N t true r k) :
    ∃ a, a k = true ∧ Inside t (R n + r - cost (digit a) n t - w k) := by
  obtain ⟨b,hb⟩ := g
  let v := fun i => decide (i ≤ k)
  let a (i : ℕ) := if i ≤ start N then v i else b i
  have hc : cost (digit v) n (start N) = R n - R k := by
    rw [cost_join _ hn.le hk]
    have h1 : cost (digit v) n k = cost w n k :=
      cost_congr fun i _ he => by simp [digit,v,he]
    have h2 : cost (digit v) k (start N) = 0 :=
      sum_eq_zero fun i hi' => by simp [digit,v,not_le.mpr (mem_Ioc.mp hi').1]
    rw [h1,h2,add_zero,cost_w hn.le]
  refine ⟨a,by simp [a,hk,v],?_⟩
  have he : cost (digit a) n t = R n - R k + cost (digit b) (start N) t := by
    exact (cost_merge v b (hn.le.trans hk) ht).trans (by rw [hc])
  rw [he,show R n + r - (R n - R k + cost (digit b) (start N) t) - w k =
    balance true r k - cost (digit b) (start N) t by simp only [balance,fee,↓reduceIte];ring]
  exact hb

theorem force (hs : ReadyFrom d L h) (hn : h ≤ n) (hb : RareRepeats.Bad n r) :
    ∃ k t a, FixedGap d h k t L ∧ n < k ∧ a k = true ∧
      Inside t (r - cost (digit a) n t - w k) := by
  have hp := hs.1
  have hg := gs (by omega : 0 < n)
  unfold g at hg
  obtain ⟨N,hn',ha⟩ := scale (sub_pos.mpr hb.1)
    (show r-R n ≤ 2*q (2*n) by linarith [hb.2])
  obtain ⟨hj,hg'⟩ := hs.2.2 N (hn.trans hn')
  obtain ⟨k,_,_,⟨hk,hl,hg'⟩,_⟩ := hg' true _ ha
  have hnk : n < k := by unfold Window at hk;omega
  have hks : k ≤ start N := by unfold Window at hk;unfold start;omega
  have ht := hj.gap (by omega)
  obtain ⟨a,ak,ha'⟩ := repair hnk hks (by unfold start;omega) hg'
  rw [show R n + (r-R n)=r by ring] at ha'
  unfold Window at hk
  exact ⟨k,_,a,⟨hl,by omega,hj.mono (by omega) le_rfl⟩,hnk,ak,ha'⟩

end Trial
end RareRepeats
