module

public import RareRepeats.ForcedSign

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Path
open Trial

variable {d h i j : ℕ} {r : ℝ}

theorem exchange {a : ℕ → Bool} (ha : Stays a h r) (hi : h < i) (hj : i+1 < j)
    (hu : j ≤ 2*i-2) (hb : a j = true) :
    Live (i+1) (r - cost (digit a) h (i+1) - (w i - 2*w (i+1))) := by
  have hc : w j ≤ cost (digit a) (i+1) j := by
    have h : j ∈ Ioc (i+1) j := mem_Ioc.mpr ⟨hj,le_rfl⟩
    simpa [cost,digit,hb] using single_le_sum (f:=digit a) (fun n _ => dn a n) h
  have hl := (ha j (by omega)).1
  rw [cost_join _ (show h ≤ i+1 by omega) hj.le] at hl
  have hp : 0 < i := by omega
  have he : w i - 2*w (i+1) ≤ 2*q (2*i) := by
    have hw := mul_le_mul_of_nonneg_left (wq hp) (qp i).le
    have ht := wgt (Nat.succ_pos i)
    rw [qs] at ht
    rw [qd]
    nlinarith [wt hp]
  have hx : 2*q (2*i) ≤ q j := by
    have hv := qm (show j+1 ≤ 2*i by omega)
    rw [qs] at hv
    linarith
  exact ⟨by linarith [wgt (by omega : 0 < j)],
    by linarith [(ha (i+1) (by omega)).2,step hp,sq_nonneg (q i)]⟩

theorem free_sign (s : ReadyFrom d (fun _ => True) h) (hw : Irrational W)
    (ho : ThinObstruction) (hr : EvenDen r) {a : ℕ → Bool} (ha : Stays a h r) :
    Nonempty (Move (signedPlan d) h r) := by
  obtain ⟨i,hi,h0,h1,j,hj,hu,hb⟩ := change_window ha hw hr ho ((edge h)^(d+1)+2*h+1)
  have hi' : h < i := by omega
  have hg : Jump d (edge h) (i+1) :=
    lt_of_lt_of_le (by omega : (edge h)^(d+1) < i+1) (Nat.le_self_pow s.2.1.ne' _)
  let u (k : ℕ) := if k ≤ i-1 then a k else decide (k = i)
  have hc (v : ℕ → Bool) : cost (digit v) h (i+1) =
      cost (digit v) h (i-1) + digit v i + digit v (i+1) := by
    rw [cost_join _ hi'.le (Nat.le_succ _),cost_one,cost_join _ (show h ≤ i-1 by omega)
      (Nat.sub_le _ 1)]
    congr 2
    simpa [Nat.sub_add_cancel (show 1 ≤ i by omega)] using cost_one (digit v) (i-1)
  have hv : cost (digit u) h (i-1) = cost (digit a) h (i-1) :=
    cost_congr fun k _ hk => by simp [u,digit,hk]
  have he : u (i+1) = false := by simp [u,show ¬i+1 ≤ i-1 by omega]
  refine ⟨⟨i+1,i+1,u,by omega,hg,Or.inr ⟨by omega,edge_ge _,trivial,le_rfl,he⟩,?_⟩⟩
  convert exchange ha hi' hj hu hb using 1
  rw [hc,hc a,hv,show digit u i = w i by simp [digit,u,show ¬i ≤ i-1 by omega]]
  simp [signedPlan,digit,h0,h1,he]
  ring
end Path
end RareRepeats
