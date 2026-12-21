module

public import RareRepeats.SieveTime

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
open Mesh
variable {N H r X i j l : ℕ} {e : Bool} {α : ℝ}

theorem District.exclude (h : District H r N) (hs : Dim H)
    (hX : 2^r*N ≤ X) (hX' : X ≤ 3*(2^r*N))
    (hi : Bad N X e α i) (hj : Bad N X e α j) (hl : Bad N X e α l)
    (hij : Far N r i j) (hjl : Far N r j l) : False := by
  have pp := h.patch hX hX'
  obtain ⟨P,ps,pc,g⟩ := pp.locate hi.window hj.window hij h.primes
  obtain ⟨Q,qs,qc,d⟩ := pp.locate hj.window hl.window hjl h.primes
  have hc : (P ∪ Q).card ≤ 10 := by
    exact (card_union_le ..).trans (by rw [pc,qc])
  obtain ⟨Y,hy,pk⟩ := h.choose hs hX hX' hc (fun p hp =>
    (mem_union.mp hp).elim (ps p) (qs p))
  have h2 := le_trans (Nat.le_mul_of_pos_left _ (show 0 < 2^r by positivity)) hX
  have h3 := (Nat.mul_le_mul_right N h.hH).trans hX
  have h4 := h.grow.trans h.size
  have hr := Nat.one_le_pow 2 r (by have := h.hr;omega)
  have hn : 2*H ≤ N := h.hH.trans h.size
  have ht := hs.1
  have hb : 4*H ≤ 2*H*N := by nlinarith
  have h5 := pp.right
  have h6 := pp.left
  have h7 := mem_Ico.mp hy
  apply no_three (g Y hy) (d Y hy) hi hj hl pk hs
  · omega
  · rw [← mul_assoc,mul_comm H 2]
    omega
  · rw [mul_comm N, mul_assoc]
    omega
  all_goals omega

end Trial
end RareRepeats
