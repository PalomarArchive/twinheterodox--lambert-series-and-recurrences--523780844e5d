module
public import MersenneShifts.Restore
@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts

/-- A rational infinite ordinary subseries exists exactly when there is a small
rational target with a finite set of changes. -/
theorem rational_subseries_iff :
    (∃ (y : ℚ) (v : ℕ → ℝ), Expansion (y:ℝ) v ∧ ∀ i, v i = 0 ∨ v i = 1) ↔
    ∃ (x : ℚ) (u : ℕ → ℝ), 0 < x ∧ x ≤ 1/8 ∧ Expansion (x:ℝ) u ∧
      (∀ i, u i = 0 ∨ u i = 1 ∨ u i = 4) ∧ (changeSet u).Finite := by
  constructor
  · rintro ⟨y,v,he,hv⟩
    let f (i : ℕ) := value i (v i)
    have hs : HasSum f (y:ℝ) := he.2.2
    have ht := hs.tendsto_sum_nat
    obtain ⟨k,hk⟩ := (ht.eventually (lt_mem_nhds (show (y:ℝ)-1/8 < y by norm_num))).exists
    let u (i : ℕ) := if i < k then 0 else v i
    let r (i : ℕ) : ℚ := if v i = 0 then 0 else 1 / (2^i-1)
    let x := y - ∑ i ∈ Finset.range k, r i
    have hr (i : ℕ) : (r i:ℝ) = f i := by
      rcases hv i with hi|hi <;> simp [r,f,value,hi]
    have hx : (x:ℝ) = y - ∑ i ∈ Finset.range k, f i := by
      simp only [x,Rat.cast_sub,Rat.cast_sum,hr]
    have hu : HasSum (fun i => value i (u i)) (x:ℝ) := by
      have hz : ∑ i ∈ Finset.range k, value i (u i) = 0 := Finset.sum_eq_zero
        (fun i hi => by simp [u,Finset.mem_range.mp hi,value])
      rw [← hasSum_nat_add_iff' k,hz,sub_zero,hx]
      exact ((hasSum_nat_add_iff' k).mpr hs).congr_fun (fun i => by simp [u,f])
    have hv' : ∀ i, u i = 0 ∨ u i = 1 := by
      intro i
      unfold u
      split
      · exact Or.inl rfl
      · exact hv i
    have main : Expansion (x:ℝ) u := by
      refine ⟨fun i => ?_,fun N => ?_,hu⟩
      · unfold u
        split
        · exact Or.inl rfl
        · exact he.1 i
      · obtain ⟨i,hi,hni⟩ := he.2.1 (max k N)
        exact ⟨i,by omega,by simpa [u,show ¬i < k by omega] using hni⟩
    have hp : (0:ℝ) < x := by
      obtain ⟨i,_,hi⟩ := main.2.1 0
      rw [← hu.tsum_eq]
      apply hu.summable.tsum_pos (nonneg main) i
      rw [value,ite_eq_right hi]
      exact one_div_pos.mpr (sub_pos.mpr ((main.1 i).resolve_left hi).2)
    change (y:ℝ)-1/8 < ∑ i ∈ Finset.range k, f i at hk
    refine ⟨x,u,by exact_mod_cast hp,?_,main,fun i => (hv' i).imp_right Or.inl,?_⟩
    · apply (Rat.cast_le (K:=ℝ)).mp
      push_cast
      linarith
    · have hem : changeSet u = ∅ := by
        ext i
        simp only [changeSet,Set.mem_ofPred_eq,Set.notMem_empty,iff_false]
        rcases hv' i with hi|hi <;> linarith
      rw [hem]
      exact Set.finite_empty
  · rintro ⟨x,u,_,_,he,hu,hf⟩
    obtain ⟨y,hy⟩ := Restoration.finite_result he hu hf
    let v (i : ℕ) : ℝ := if u i = 0 then 0 else 1
    refine ⟨y,v,⟨fun i => ?_,fun N => ?_,?_⟩,fun i => ?_⟩
    · by_cases hi : u i = 0
      · exact Or.inl (by simp [v,hi])
      · obtain ⟨hl,hr⟩ := (he.1 i).resolve_left hi
        exact Or.inr (by simp [v,hi,hl.trans_lt hr])
    · obtain ⟨i,hi,hv⟩ := he.2.1 N
      exact ⟨i,hi,by simp [v,hv]⟩
    · apply hy.congr_fun
      intro i
      by_cases hi : u i = 0 <;> simp [restoredTerm,v,value,ordinary,hi]
    · unfold v; split <;> simp

end MersenneShifts
