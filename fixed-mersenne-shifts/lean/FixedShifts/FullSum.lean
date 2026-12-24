module

public import FixedShifts.Restore
public import FixedShifts.LambertVariation.Common
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace FixedShifts
open Filter Finset
open scoped Classical

open LambertVariation

/-- With constant coefficients a prime has two unitary divisors, both contributing one.
The coloring lemma with ε = 1 requires at least one successful index, which is impossible. -/
theorem ordinary_irrational : Irrational (∑' n, weight ordinary n) := by
  rintro ⟨q,hq⟩
  have eq : value 2 (fun _ => 1) = (q : ℝ) := by
    rw [hq]
    have hs : Summable (fun n : ℕ => (1:ℝ) / (2^n-1)) :=
      (summable_nat_add_iff 1).mp (by
        simpa [ordinary,weight] using (show Summable (fun n => weight ordinary n) from conv ordinary))
    simp only [value,Int.cast_one,Nat.cast_ofNat]
    rw [← hs.sum_add_tsum_nat_add 1]
    simp [weight,ordinary]
  have seq := Sequence.of_rat (f := fun _ => 1) (b := 2) (C := 1)
    (by decide) (by simp) (by simp) (by simp [Set.infinite_univ]) ⟨q,eq⟩
  obtain ⟨K,L,g,hg,h⟩ := Cube.coloring seq.some (fun _ => Or.inr rfl)
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (L+1)
  obtain ⟨Y,_,hy⟩ := h (g p) (hg p)
  have hmono : ∀ r ∈ p.primeFactors, L < r ∧ g r = g p := by
    simp [hp.primeFactors,show L < p from hl]
  obtain ⟨i,hi⟩ := (hy p hp.one_lt hmono 1 zero_lt_one).exists
  have hempty : Cube.successful (fun _ => 1) p (Y i) = ∅ := by
    have hdiv : p.divisors.filter (fun d => d.Coprime (p/d)) = {1,p} := by
      rw [hp.divisors,filter_eq_self]
      intro d hd
      rcases mem_insert.mp hd with rfl|hd
      · simp
      · obtain rfl := mem_singleton.mp hd
        simp [Nat.div_self hp.pos]
    ext n
    simp [Cube.successful,hdiv,sum_pair hp.ne_one.symm]
  norm_num [hempty] at hi

end FixedShifts
