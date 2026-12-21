module

public import RareRepeats.Interior

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial

def Window (N k : ℕ) := 122*N ≤ 100*k ∧ 100*k ≤ 126*N

def start (N : ℕ) := 19*N/10

def Amplitude (N : ℕ) (e : Bool) (α : ℝ) :=
  0 ≤ α ∧ α ≤ 2*q (2*N) ∧ (e = true → q (2*N+2) < α)

def fee (e : Bool) (k : ℕ) := if e then w k else q k

def balance (e : Bool) (α : ℝ) (k : ℕ) := R k + α - fee e k

def Good (N t : ℕ) (e : Bool) (α : ℝ) (k : ℕ) :=
  ∃ a, Inside t (balance e α k - cost (digit a) (start N) t)

variable {N k t : ℕ} {α : ℝ} {e : Bool}

theorem safe (hn : 40 ≤ N) (hk : Window N k) (ha : Amplitude N e α) :
    Inside (start N) (balance e α k) := by
  unfold Window at hk
  have h1 := qm (show start N + 2 ≤ 2*N by unfold start; omega)
  have h2 := qm (show 2*N+2+1 ≤ 2*k by omega)
  have h3 := qm (show 2*N ≤ 2*k by omega)
  rw [qs,qs] at h1
  rw [qs] at h2
  have h := gs (show 0 < k by omega)
  have hr := rgt (start N)
  unfold balance fee
  unfold g at h
  split
  · rename_i he
    exact ⟨by linarith [ha.2.2 he],by linarith [ha.2.1,wgt (show 0 < k by omega),defect k,qp (2*N)]⟩
  · exact ⟨by linarith [ha.1,rgt k],by linarith [ha.2.1,defect k,qp (2*N)]⟩

def coeff (N k t : ℕ) (e : Bool) (a : ℕ → Bool) (i : ℕ) : ℕ :=
  if N < i ∧ i ≤ k then 1 + if i = k ∧ e then 1 else 0
  else if start N < i ∧ i ≤ t ∧ a i then 1 else 0

def value (f : ℕ → ℕ) (t : ℕ) := ∑ i ∈ Ioc 0 t, (f i : ℝ) * w i

theorem measured (hn : 40 ≤ N) (hk : Window N k) (ht : start N ≤ t)
    (a : ℕ → Bool) :
    value (coeff N k t e a) t =
      R N - R k + (if e then w k else 0) + cost (digit a) (start N) t := by
  unfold Window at hk
  have nk : N < k := by omega
  have ks : k ≤ start N := by unfold start; omega
  let f i := (coeff N k t e a i : ℝ) * w i
  change cost f 0 t = _
  have h0 : cost f 0 N = 0 := by
    apply sum_eq_zero
    intro i hi
    have := (mem_Ioc.mp hi).2
    simp [f,coeff,not_lt.mpr this,show ¬ start N < i by omega]
  have h1 : cost f N k = R N - R k + (if e then w k else 0) := by
    have h : cost f N k =
        ∑ i ∈ Ioc N k, (w i + if i = k then (if e then w k else 0) else 0) := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨u,v⟩ := mem_Ioc.mp hi
      by_cases eq : i = k
      · subst i
        cases e <;> simp [f,coeff,u]; ring
      · simp [f,coeff,u,v,eq]
    rw [h,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_Ioc.mpr ⟨nk,le_rfl⟩ : k ∈ Ioc N k)]
    rw [←cost_w nk.le]
    rfl
  have h2 : cost f k (start N) = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨u,v⟩ := mem_Ioc.mp hi
    simp [f,coeff,not_le.mpr u, not_lt.mpr v]
  have h3 : cost f (start N) t = cost (digit a) (start N) t := by
    refine cost_congr fun i hi hi' => ?_
    simp [f,coeff,not_le.mpr (ks.trans_lt hi),hi,hi',digit,ite_mul]
  rw [cost_join _ (Nat.zero_le N) (by omega),cost_join _ nk.le (by omega),
    cost_join _ ks ht,h0,h1,h2,h3,zero_add,zero_add]

end Trial
end RareRepeats
