module

public import RareRepeats.Repair

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
variable {d h t n k : ℕ} {L : ℕ → Prop} {r : ℝ}

theorem plus_gap (hs : ReadyFrom d L h) (hn : h ≤ n)
    (z : Window (n+1) k ∧ L k ∧ Good (n+1) t false (w (n+1)-r) k)
    (hj : Jump d (2*(n+1)) t) :
    FixedGap d h k t L ∧ ∃ a, Inside t (r - cost (digit a) n t + q k) := by
  obtain ⟨hk,hl,b,hu⟩ := z
  have hp := hs.1
  unfold Window at hk
  have ht := hj.gap (by omega)
  refine ⟨⟨hl,by omega,hj.mono (by omega) le_rfl⟩,?_⟩
  let T := start (n+1)
  have hT : k ≤ T := by unfold T start;omega
  have ht' : T ≤ t := by unfold T start;omega
  let u := fun i => decide (k < i)
  let a (i : ℕ) := if i ≤ T then u i else flip b i
  let v := fun _ : ℕ => true
  let c (i : ℕ) := if i ≤ n+1 then v i else a i
  have h1 : cost (digit a) (n+1) t = R k - R t - cost (digit b) T t := by
    unfold a
    rw [cost_merge u (flip b) (by omega) ht',cost_flip b ht']
    have h2 : cost (digit u) (n+1) T = R k - R T := cost_fill (by omega) hT
    rw [h2]
    ring
  have h2 : cost (digit c) n t = w (n+1) + (R k - R t - cost (digit b) T t) := by
    unfold c
    rw [cost_merge v a (by omega) (by omega),cost_one,h1]
    rfl
  refine ⟨c,?_⟩
  rw [h2,show r - (w (n+1) + (R k - R t - cost (digit b) T t)) + q k =
    R t - (balance false (w (n+1)-r) k - cost (digit b) T t) by
      simp only [balance,fee,Bool.false_eq_true,↓reduceIte]
      ring]
  exact widen hu

theorem add_pair (hs : ReadyFrom d L h) (hn : h ≤ n) (hb : RareRepeats.Bad (n+1) r) :
    ∃ i j t, i < j ∧ n ≤ t ∧
      (FixedGap d h i t L ∧ ∃ a, Inside t (r - cost (digit a) n t + q i)) ∧
      (FixedGap d h j t L ∧ ∃ a, Inside t (r - cost (digit a) n t + q j)) := by
  have ha : Amplitude (n+1) false (w (n+1)-r) := by
    have hh := gs (Nat.succ_pos n)
    unfold g at hh
    exact ⟨sub_nonneg.mpr hb.2,by linarith [hb.1],by simp⟩
  obtain ⟨hj,hg⟩ := hs.2.2 (n+1) (by omega)
  obtain ⟨i,j,ij,z,w⟩ := hg false _ ha
  exact ⟨i,j,_,ij,le_trans (by omega) (hj.gap (by omega)).le,plus_gap hs hn z hj,plus_gap hs hn w hj⟩

end Trial
end RareRepeats
