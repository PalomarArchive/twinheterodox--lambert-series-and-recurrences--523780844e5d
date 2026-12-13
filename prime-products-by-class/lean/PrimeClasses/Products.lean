module

public import PrimeClasses.Sparse

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
open scoped Classical

theorem squarefree_sum (E : Finset ℕ) (h : ∀ m ∈ E, Squarefree m) :
    ∑ m ∈ E, (m:ℝ)⁻¹ ≤ Real.exp (∑ p ∈ E.biUnion Nat.primeFactors, (p:ℝ)⁻¹) := by
  let F := E.biUnion Nat.primeFactors
  have hh : Set.InjOn Nat.primeFactors (E : Set ℕ) := by
    intro m hm n hn he
    exact (Nat.prod_primeFactors_of_squarefree (h m hm)).symm.trans
      ((congrArg (fun S : Finset ℕ => ∏ p ∈ S, p) he).trans (Nat.prod_primeFactors_of_squarefree (h n hn)))
  have hs : E.image Nat.primeFactors ⊆ F.powerset := by
    intro T ht
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr fun p hp => mem_biUnion.mpr ⟨m,hm,hp⟩
  calc
    _ = ∑ T ∈ E.image Nat.primeFactors, ∏ p ∈ T, (p:ℝ)⁻¹ := by
      rw [sum_image hh]
      apply sum_congr rfl
      intro m hm
      rw [prod_inv_distrib,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree (h m hm)]
    _ ≤ ∑ T ∈ F.powerset, ∏ p ∈ T, (p:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => prod_nonneg fun _ _ => by positivity)
    _ = ∏ p ∈ F, (1+(p:ℝ)⁻¹) := (prod_one_add _).symm
    _ ≤ _ := by
      rw [Real.exp_sum]
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _

variable {ι : Type} [Fintype ι] {C : ι → Set ℕ}

theorem sparse_layer (j : ι → ℕ) (hs : ∀ i, 0 < j i → Summable (recip (C i))) :
    Summable (fun m : ℕ => if layer C j m then (m:ℝ)⁻¹ else 0) := by
  let U := univ.filter (fun i => 0 < j i)
  let f := fun p => ∑ i ∈ U, recip (C i) p
  have hf : Summable f := summable_sum (f:=fun i => recip (C i))
    (fun i hi => hs i (mem_filter.mp hi).2)
  apply summable_of_sum_le (c:=Real.exp (∑' p,f p)) (fun p => by dsimp; split <;> positivity)
  intro E
  rw [← sum_filter]
  let S := E.filter (layer C j)
  refine (squarefree_sum S (fun _ h => (mem_filter.mp h).2.1)).trans (Real.exp_le_exp.mpr ?_)
  refine le_trans ?_ (hf.sum_le_tsum (S.biUnion Nat.primeFactors)
    (fun _ _ => sum_nonneg fun _ _ => recip_nn _ _))
  apply sum_le_sum
  intro p hp
  obtain ⟨m,hm,hpm⟩ := mem_biUnion.mp hp
  have h := (mem_filter.mp hm).2
  obtain ⟨i,hi⟩ := h.2.1 p hpm
  have hi' : i ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← h.2.2]
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hpm,hi⟩⟩
  have he : recip (C i) p = (p:ℝ)⁻¹ := ite_eq_left hi
  exact he.ge.trans (single_le_sum (f:=fun i => recip (C i) p) (fun _ _ => recip_nn _ _) hi')

theorem unbounded (sep : separated C) (hp : primesOnly C) (hi : ∀ i, (C i).Infinite)
    (j : ι → ℕ) (hj : 0 < deg j) (N : ℕ) : ∃ m, N < m ∧ layer C j m := by
  choose E he hc using fun i => ((hi i).sdiff (Set.finite_Iic N)).exists_subset_card_eq (j i)
  obtain ⟨hm,hf⟩ := combine sep hp E (fun i _ h => (he i h).1)
  rw [show (fun i => (E i).card) = j from funext hc] at hm
  have hn : ∃ i, 0 < j i := by
    by_contra! h
    simp [deg,fun i => Nat.eq_zero_of_le_zero (h i)] at hj
  obtain ⟨i,hi'⟩ := hn
  obtain ⟨p,hp'⟩ := card_pos.mp ((hc i).symm ▸ hi' : 0 < (E i).card)
  have hpm : p ∈ (assemble E).primeFactors := hf.symm ▸ mem_biUnion.mpr ⟨i,mem_univ _,hp'⟩
  exact ⟨_,(lt_of_not_ge (he i hp').2).trans_le
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hm.1.ne_zero) (Nat.dvd_of_mem_primeFactors hpm)),hm⟩

end PrimeClasses
