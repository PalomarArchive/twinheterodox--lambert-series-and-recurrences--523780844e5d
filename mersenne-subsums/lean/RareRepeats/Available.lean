module

public import RareRepeats.Jump

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
open Filter

theorem available (hp : PrimeEstimate) :
    ∃ d : ℕ, 0 < d ∧ ∀ L, Ready L → ∀ᶠ N in atTop, Available d N L := by
  obtain ⟨d,hd,hs⟩ := choice hp
  refine ⟨2*d,by omega,?_⟩
  intro L hl
  filter_upwards [hs,hl,eventually_ge_atTop 1,(depths hd).eventually (eventually_ge_atTop 8)]
    with N hn hl hn' hx
  obtain ⟨s,hg,hw⟩ := hl
  unfold Available
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  refine ⟨reaches hd hn' hx,?_⟩
  intro e α ha
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (hn s hg e α ha)
  obtain ⟨hi,gi⟩ := mem_filter.mp hi
  obtain ⟨hj,gj⟩ := mem_filter.mp hj
  rcases ne.lt_or_gt with ij|ji
  · exact ⟨i,j,ij,⟨hg.2.2 i hi,hw i hi,gi⟩,hg.2.2 j hj,hw j hj,gj⟩
  exact ⟨j,i,ji,⟨hg.2.2 j hj,hw j hj,gj⟩,hg.2.2 i hi,hw i hi,gi⟩

theorem scale {n : ℕ} {α : ℝ} (hp : 0 < α) (hu : α ≤ 2*q (2*n)) :
    ∃ N, n ≤ N ∧ Amplitude N true α := by
  have he : ∃ i : ℕ, α > q (2*i+2) :=
    ((qzero.eventually (gt_mem_nhds hp)).exists.elim fun i hi =>
      ⟨i,lt_of_le_of_lt (qm (by omega : i ≤ 2*i+2)) hi⟩)
  let M := Nat.find he
  have hg : q (2*M+2) < α := Nat.find_spec he
  by_cases h : M ≤ n
  · exact ⟨n,le_rfl,hp.le,hu,fun _ => (qm (by omega : 2*M+2 ≤ 2*n+2)).trans_lt hg⟩
  have hx : α ≤ q (2*(M-1)+2) :=
    le_of_not_gt (fun z => (show M-1 < M by omega).not_ge (Nat.find_min' he z))
  rw [show 2*(M-1)+2=2*M by omega] at hx
  exact ⟨M,by omega,hp.le,by linarith,fun _ => hg⟩

end Trial
end RareRepeats
