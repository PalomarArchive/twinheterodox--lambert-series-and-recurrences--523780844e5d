module

public import RareRepeats.Columns
public import RareRepeats.Propagation

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial.Early

abbrev Word := ℕ → ℕ
def Step (u v : Word) (J L E : ℕ) (c : ℕ → ℤ) :=
  ∀ n, E ≤ n → c (n+1) - 2*c n = column u J L (n+1) - column v J L (n+1)

variable {u v : Word} {J L E n i : ℕ} {c : ℕ → ℤ}

theorem col_sub (u v : Word) (J L n : ℕ) :
    column u J L n - column v J L n =
      ∑ d ∈ Icc J L, if d ∣ n then (u d : ℤ) - v d else 0 := by
  unfold column
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  split <;> simp

theorem Step.one (r : Step u v J L E c) (hn : E ≤ n)
    (hj : J ≤ i) (hl : i ≤ L) (hi : i ∣ n+1)
    (h : ∀ d ∈ Icc J L, d ∣ n+1 → d ≠ i → u d = v d) :
    c (n+1) - 2*c n = (u i : ℤ) - v i := by
  rw [r n hn,col_sub,sum_eq_single_of_mem i (mem_Icc.mpr ⟨hj,hl⟩),ite_eq_left hi]
  intro d hd hne
  split
  · rename_i hdiv
    rw [h d hd hdiv hne,sub_self]
  · rfl

theorem Step.blank (r : Step u v J L E c) (hn : E ≤ n)
    (h : ∀ d ∈ Icc J L, d ∣ n+1 → u d = v d) :
    c (n+1) = 2*c n := by
  rw [← sub_eq_zero,r n hn,col_sub]
  refine sum_eq_zero fun d hd => ?_
  split
  · rename_i hdiv
    rw [h d hd hdiv,sub_self]
  · rfl

theorem Step.low (r : Step u v J L E c) (hn : E ≤ n)
    (hj : J ≤ n+1) (hl : n+1 ≤ L)
    (h : ∀ d ∈ Icc J L, d ∣ n+1 → d < n+1 → u d = v d) :
    c (n+1) - 2*c n = (u (n+1) : ℤ) - v (n+1) :=
  r.one hn hj hl dvd_rfl fun d hd hdiv hne =>
    h d hd hdiv (lt_of_le_of_ne (Nat.le_of_dvd (Nat.succ_pos n) hdiv) hne)

end Trial.Early
end RareRepeats
