module

public import PrimeClasses.Bounds
public import PrimeClasses.Packs
public import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
open scoped Classical

variable {D : ℕ} [NeZero D]

def classes (D : ℕ) (i : (ZMod D)ˣ) := {p : ℕ | p.Prime ∧ (p:ZMod D) = (i:ZMod D)}

theorem classes_disjoint (D : ℕ) : separated (classes D) :=
  fun _ _ _ h h' => Units.ext (h.2.symm.trans h'.2)

theorem classes_prime (D : ℕ) : primesOnly (classes D) := fun _ _ h => h.1

theorem classes_infinite (D : ℕ) [NeZero D] (i : (ZMod D)ˣ) : (classes D i).Infinite :=
  Nat.infinite_setOfPred_prime_and_eq_mod i.isUnit

def label (j : (ZMod D)ˣ → ℕ) := (deg j,∏ i, i^(j i))

def group (k : ℕ × (ZMod D)ˣ) :=
  (Fintype.piFinset (fun _ : (ZMod D)ˣ => range (k.1+1))).filter (fun j => label j = k)

theorem group_iff (k : ℕ × (ZMod D)ˣ) (j : (ZMod D)ˣ → ℕ) : j ∈ group k ↔ label j = k := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro rfl
  exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => mem_range.mpr (Nat.lt_succ_of_le (coord j i))),rfl⟩

theorem group_nonempty (k : ℕ × (ZMod D)ˣ) (hk : 0 < k.1) : (group k).Nonempty := by
  let j := fun i : (ZMod D)ˣ => (if i=1 then k.1-1 else 0) + (if i=k.2 then 1 else 0)
  refine ⟨j,(group_iff k j).mpr (Prod.ext ?_ ?_)⟩
  · change deg j = k.1
    simp [deg,j,sum_add_distrib,Nat.sub_add_cancel hk]
  change (∏ i, i^j i) = k.2
  simp only [j,pow_add,prod_mul_distrib]
  simp

theorem label_of_layer {j : (ZMod D)ˣ → ℕ} {m : ℕ} (h : layer (classes D) j m) :
    (label j).1 = m.primeFactors.card ∧ ((label j).2 : ZMod D) = (m:ZMod D) := by
  let F := factors (classes D) m
  have hu : univ.biUnion F = m.primeFactors := by
    ext p
    rw [mem_biUnion]
    constructor
    · rintro ⟨_,_,hi⟩
      exact (mem_filter.mp hi).1
    intro hp
    obtain ⟨i,hi⟩ := h.2.1 p hp
    exact ⟨i,mem_univ _,mem_filter.mpr ⟨hp,hi⟩⟩
  have hd : (↑(univ : Finset (ZMod D)ˣ) : Set (ZMod D)ˣ).PairwiseDisjoint F := by
    intro i _ l _ hil
    exact disjoint_left.mpr fun p hi hl => hil (classes_disjoint D i l p (mem_filter.mp hi).2 (mem_filter.mp hl).2)
  have hc : ∀ i, j i = (F i).card := fun i => (congrFun h.2.2 i).symm
  constructor
  · change deg j = _
    rw [← hu,card_biUnion hd]
    exact sum_congr rfl fun i _ => hc i
  change (Units.coeHom (ZMod D)) (∏ i, i ^ j i) = (m:ZMod D)
  have hm := Nat.prod_primeFactors_of_squarefree h.1
  rw [← hu,prod_biUnion hd] at hm
  rw [map_prod,← hm,Nat.cast_prod]
  apply prod_congr rfl
  intro i _
  rw [Nat.cast_prod,map_pow,hc,← prod_const]
  exact prod_congr rfl fun p hp => (show p ∈ classes D i from (mem_filter.mp hp).2).2.symm

def congruent (k : ℕ × (ZMod D)ˣ) (m : ℕ) :=
  Squarefree m ∧ m.primeFactors.card = k.1 ∧ (m:ZMod D) = k.2

theorem congruent_iff (k : ℕ × (ZMod D)ˣ) (m : ℕ) :
    congruent k m ↔ ∃ j ∈ group k, layer (classes D) j m := by
  constructor
  · rintro ⟨hs,hc,hm⟩
    have hl : layer (classes D) (counts (classes D) m) m := by
      refine ⟨hs,?_,rfl⟩
      intro p hp
      have hu : IsUnit (m:ZMod D) := hm.symm ▸ k.2.isUnit
      have hv := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_of_mem_primeFactors hp)) hu
      exact ⟨hv.unit,Nat.prime_of_mem_primeFactors hp,hv.unit_spec.symm⟩
    obtain ⟨h₁,h₂⟩ := label_of_layer hl
    exact ⟨_,(group_iff _ _).mpr (Prod.ext (h₁.trans hc) (Units.ext (h₂.trans hm))),hl⟩
  rintro ⟨j,hj,hl⟩
  rw [← (group_iff _ _).mp hj]
  obtain ⟨h₁,h₂⟩ := label_of_layer hl
  exact ⟨hl.1,h₁.symm,h₂.symm⟩

end PrimeClasses
