module

public import RareRepeats.Record

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial.Early

abbrev Label (A C : ℕ) := Fin (4*A) × Fin 2 × Fin (2*C+1) × (Fin (2*C+1) → Fin 3)

def Late (N C : ℕ) (e : Bool) (α : ℝ) (k : ℕ) :=
  ∀ j, ∀ f, Failed N k j e α f → C*N < j

def Codes (N M A C : ℕ) (e : Bool) (α : ℝ) (k : ℕ) (b : Label A C) :=
  let J := b.1.val*M
  let p := b.2.2.1.val
  ∃ j ≤ C*N, ∃ f, Failed N k j e α f ∧ J ≤ k ∧ k ≤ J+M ∧ J+M ≤ start N ∧
    M ≤ J ∧ k%2 = b.2.1.val ∧ Fit J M p j ∧
    ∀ r : Fin (2*C+1), f (r.val*(J-M)+M-1) = (b.2.2.2 r).val

variable {N M A C k l : ℕ} {e : Bool} {α : ℝ} {b : Label A C}

theorem unique_order (hm : 0 < M) (size : 2*(2*(C*N))+2 ≤ 2^M)
    (u : Codes N M A C e α k b) (v : Codes N M A C e α l b) : l ≤ k := by
  obtain ⟨j,jh,f,hf,a,_,he,hj,ku,x,hx⟩ := u
  obtain ⟨s,sh,g,hg,_,d,_,_,lv,y,hy⟩ := v
  by_contra! lt
  apply distinguish hf hg a d (by omega) he hj hm (by omega) (by omega) size x y
  intro r _ hr
  have z := b.2.2.1.isLt
  let t : Fin (2*C+1) := ⟨r,by omega⟩
  exact (hx t).trans (hy t).symm

theorem exists_label (ha : A = 200*(C+1)) (hm : 1 ≤ M)
    (mn : M*A ≤ N) (nm : N ≤ 2*A*M) (h : ¬ Late N C e α k) :
    ∃ b : Label A C, Codes N M A C e α k b := by
  unfold Late at h
  push Not at h
  obtain ⟨j,f,hf,hj⟩ := h
  let J := k/M*M
  have low : J ≤ k := Nat.div_mul_le_self k M
  have high : k < J+M := by
    have : k < (k/M+1)*M := (Nat.lt_mul_div_succ k hm).trans_eq (mul_comm _ _)
    rwa [Nat.succ_mul] at this
  have small : 100*(C+1)*(M+1) ≤ N := by
    apply le_trans _ mn
    rw [mul_comm M A,ha]
    nlinarith [Nat.mul_le_mul_left (C+1) hm]
  have tiny : 100*M ≤ N := by nlinarith [Nat.zero_le (C*M)]
  have hw := hf.window
  have past := hf.past
  unfold Window at hw
  unfold start at past
  have nj : N ≤ J := by omega
  have ba : k/M < 4*A := (Nat.div_lt_iff_lt_mul hm).mpr (by
    rw [show 4*A*M = 2*(2*A*M) by ring]; omega)
  obtain ⟨p,hp,fit⟩ := fit (by omega : 0 < J) (by omega : 3*J < 2*j)
    (hj.trans (Nat.mul_le_mul_left C nj)) (small.trans nj)
  let b : Label A C := (⟨k/M,ba⟩,⟨k%2,by omega⟩,⟨p,by omega⟩,
    fun r => ⟨f (r.val*(J-M)+M-1),Nat.lt_succ_of_le (hf.cap _)⟩)
  exact ⟨b,j,hj,f,hf,low,high.le,show J+M ≤ start N by unfold start; omega,
    show M ≤ J by omega,rfl,fit,fun _ => rfl⟩

end Trial.Early
end RareRepeats
