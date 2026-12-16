module

public import LambertDigits.Law
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset

namespace Digits

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact,ih,Nat.factorial_succ]

theorem selected {n : ℕ} (h : 5 ≤ n) (hn : n ≤ 30000) :
    Nat.gcd n (fact (min 173 (n-1))) = 1 ↔ n.Prime := by
  rw [fact_eq,← Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro hc
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
    intro m hm hle hd
    have hs := Nat.le_sqrt.mp hle
    have hh : m ≤ min 173 (n-1) := by
      apply le_min
      · by_contra! he
        nlinarith
      · have : m<n := by nlinarith
        omega
    have he := (hc.of_dvd_left hd).eq_one_of_dvd (Nat.dvd_factorial (by omega) hh)
    omega
  · intro hp
    rw [hp.coprime_iff_not_dvd,hp.dvd_factorial]
    omega

def segment (x n : ℕ) := (Ico x (x+n)).filter (fun p => p ≤ 30000 ∧ Nat.Prime p)

theorem single_correct {x : ℕ} (hx : 5 ≤ x) :
    Correct (segment x 1) (if x ≤ 30000 then single x else emptyPack) := by
  have he : segment x 1 = if x ≤ 30000 ∧ x.Prime then {x} else ∅ := by
    rw [segment,Nat.Ico_succ_singleton,filter_singleton]
  rw [he]
  by_cases h : x ≤ 30000
  · simp only [h, true_and, ite_true,single,selected hx h]
    split
    next hp => exact correct_one hp hx
    exact correct_empty
  · simp only [h,false_and,ite_false]
    exact correct_empty

theorem segment_split (x m : ℕ) :
    segment x (m*2) = segment x m ∪ segment (x+m) m := by
  rw [segment,segment,segment,← filter_union,Ico_union_Ico_eq_Ico (by omega) (by omega),
      show x+m+m=x+m*2 by omega]

theorem snapshot_correct (d x : ℕ) (hx : 5 ≤ x) :
    Correct (segment x (2^d)) (snapshot d x) := by
  induction d generalizing x with
  | zero => exact single_correct hx
  | succ d ih =>
    rw [snapshot,pow_succ,segment_split]
    apply (ih x hx).join (ih (x+2^d) (hx.trans (Nat.le_add_right x _)))
    rw [disjoint_left]
    intro p hp hq
    have := (mem_Ico.mp (mem_filter.mp hp).1).2
    exact (this.not_ge (mem_Ico.mp (mem_filter.mp hq).1).1)

theorem combined_correct : Correct large combined := by
  have he : large = segment 5 (2^15) := by
    ext p
    rw [large,segment,mem_filter,mem_filter,mem_Ico,mem_Ico]
    norm_num
    by_cases hp : p.Prime <;> simp only [hp,and_true,and_false]
    omega
  rw [he]
  exact snapshot_correct 15 5 (by decide)

end Digits
end LambertDigits
