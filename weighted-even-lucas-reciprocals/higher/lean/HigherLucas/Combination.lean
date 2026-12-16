module

public import HigherLucas.Antisymmetric

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset


variable {b : ℝ} {m k r : ℕ}

def weight (b : ℝ) (m k r i s : ℕ) := entry b k (2*m+1) r (k+i) s
def other (b : ℝ) (m k r i s : ℕ) := entry b k (2*m+1) r (k-1-i) s

def atom (b : ℝ) (m k r i s : ℕ) :=
  weight b m k r i s * (correction b s i - 2*(-1:ℝ)^i * combination b m s) -
  other b m k r i s * (correction b⁻¹ s i - 2*(-1:ℝ)^i * combination b m s)

def piece (b : ℝ) (m k r i s j : ℕ) :=
  other b m k r i s * shiftedTerm b s (-(pole i)) j +
  weight b m k r i s * shiftedTerm b s (pole i) j

lemma piece_sum (hb : 1 < b) (k r i : ℕ) {s : ℕ} (hs : s ∈ range (2*m+1)) :
    HasSum (piece b m k r i s)
      ((atom b m k r i s + (other b m k r i s + weight b m k r i s))/2) := by
  have he : s ≤ 2*m := Nat.le_of_lt_succ (mem_range.mp hs)
  convert (((lower_shift hb he i).sum.mul_left (other b m k r i s)).add
    ((upper_shift hb he i).sum.mul_left (weight b m k r i s))) using 1
  · rfl
  unfold atom
  ring

lemma atom_zero (hb : 1 < b) (hk : 2 ≤ k) (hr : r ≤ m) :
    ∑ i ∈ range k, ∑ s ∈ range (2*m+1), (other b m k r i s + weight b m k r i s) = 0 := by
  have h := entry_total hb hk (by omega : 2*r < 2*m+1)
  rw [split_sum] at h
  simpa only [other, weight, sum_add_distrib] using h

lemma piece_total (hb : 1 < b) (hk : 2 ≤ k) (hr : r ≤ m) (j : ℕ) :
    ∑ i ∈ range k, ∑ s ∈ range (2*m+1), piece b m k r i s j =
      2*sample b k (2*m+1) r j := by
  rw [sample_eq hb hk (by omega),split_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [piece,other,weight,sum_add_distrib,axis_left (mem_range.mp hi),axis_right]

theorem linear_form (hb : 1 < b) (hk : 2 ≤ k) (hr : r ≤ m) :
    HasSum (fun j ↦ 4*sample b k (2*m+1) r j)
      (∑ i ∈ range k, ∑ s ∈ range (2*m+1), atom b m k r i s) := by
  have h : HasSum
      (fun j ↦ ∑ i ∈ range k, ∑ s ∈ range (2*m+1), piece b m k r i s j)
      (∑ i ∈ range k, ∑ s ∈ range (2*m+1),
        (atom b m k r i s + (other b m k r i s + weight b m k r i s))/2) :=
    hasSum_sum fun i _ ↦ hasSum_sum fun _ hs ↦ piece_sum hb k r i hs
  simp_rw [piece_total hb hk hr, ← Finset.sum_div] at h
  have he := atom_zero hb hk hr
  simp only [sum_add_distrib] at he h
  rw [he,add_zero] at h
  convert h.mul_left 2 using 1
  · funext j;ring
  · ring

end HigherLucas
