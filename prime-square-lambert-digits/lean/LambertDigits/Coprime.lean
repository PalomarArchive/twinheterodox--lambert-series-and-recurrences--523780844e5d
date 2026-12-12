module

public import LambertDigits.Words

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

open scoped Classical

def selection (D : Set ℕ) (d : ℕ) : ℤ := if d ∈ D then 1 else 0

def Sparse (D : Set ℕ) : Prop :=
  D.Infinite ∧ (∀ d ∈ D, 2 ≤ d) ∧ D.Pairwise Nat.Coprime ∧ Summable (weight (selection D))

def modified (b : ℕ) (D : Set ℕ) : Set UnitAddCircle :=
  {y | ∃ (r : ℕ → ℕ) (v : ℝ), (∀ᶠ i in atTop, r i = 0) ∧
    HasSum (fun d => (selection D d:ℝ)*phase b d (r d)) v ∧ y = (v:UnitAddCircle)}

theorem sparse_irrational (b : ℕ) (D : Set ℕ) (hb : 2 ≤ b) (hd : Sparse D) :
    Irrational (value b (selection D)) := by
  rintro ⟨q,hq⟩
  have hf := (SparseLambert.rational_iff b (selection D) hb hd.2.2.2).mp ⟨q,hq.symm⟩
  exact hd.1 (hf.subset (by intro d h; simp [selection,h]))

theorem original_modified (b : ℕ) (D : Set ℕ) (hb : 2 ≤ b) (hd : Sparse D) :
    (value b (selection D) : UnitAddCircle) ∈ modified b D := by
  refine ⟨fun _ => 0,value b (selection D),Eventually.of_forall (fun _ => rfl),?_,rfl⟩
  rw [show value b (selection D) = _ from SparseLambert.at_zero b (selection D)]
  exact (SparseLambert.convergence b (selection D) hb hd.2.2.2 0).hasSum

theorem realizable (b : ℕ) (D : Set ℕ) (hb : 2 ≤ b) (hd : Sparse D) :
    modified b D ⊆ (law b (selection D)).support := by
  rintro _ ⟨r,v,_,hv,rfl⟩
  apply prescribed_support _ _ hb hd.2.2.2 _ _ hv.tendsto_sum_nat
  apply Eventually.of_forall
  intro J
  let S := (range J).filter fun i => i ∈ D
  let M := ∏ i ∈ S, i
  have hS : ∀ i ∈ S, i < J ∧ i ∈ D := by simp [S]
  have hp : ∀ i ∈ S, 0 < i := fun i hi =>
    lt_of_lt_of_le (by decide : 0 < 2) (hd.2.1 _ (hS i hi).2)
  have hM : 0 < M := prod_pos hp
  have ht : (S:Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun _ hi _ hj hne => hd.2.2.1 (hS _ hi).2 (hS _ hj).2 hne
  obtain ⟨u,hu⟩ := Nat.chineseRemainderOfFinset r id S (fun i hi => (hp i hi).ne') ht
  refine ⟨M,u%M,Nat.mod_lt _ hM,?_,?_⟩
  · intro d h
    by_cases he : d ∈ D
    · have hc : Nat.Coprime d M :=
        Nat.Coprime.prod_right (fun i hi => hd.2.2.1 he (hS _ hi).2
          ((hS i hi).1.trans_le h).ne')
      exact .inl (by rw [hc.gcd_eq_one];exact one_dvd _)
    exact .inr (by simp [selection,he])
  intro x hx
  apply sum_congr rfl
  intro d hh
  by_cases he : d ∈ D
  · have hmem : d ∈ S := mem_filter.mpr ⟨hh,he⟩
    have hv : d ∣ M := dvd_prod_of_mem (fun i => i) hmem
    have hm := compatible_mod d M (hp d hmem) hM hv x
    have hu' : u%d=r d%d := hu d hmem
    rw [hx,Nat.mod_mod_of_dvd _ hv,hu'] at hm
    rw [randomTerm,← hm,phase_period]
  simp [randomTerm,selection,he]

end LambertDigits
