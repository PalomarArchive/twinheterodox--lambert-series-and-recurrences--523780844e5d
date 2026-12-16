module

public import HigherLucas.Bounds
public import WeightedLucas.Strides
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace HigherLucas
open Real IntermediateField Submodule


theorem triple (b : ℝ) (hb : 1 < b) (t : ℕ) (ht : (t:ℝ) = b+b⁻¹) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ 10 ∧ LinearIndependent ℚ ![value b j,value b 1,(1:ℝ)] := by
  let v : Fin 2 → ℝ := ![value b 1,1]
  have hv : LinearIndependent ℚ v := first_pair b hb t ht
  have hh := rank_three b hb t ht
  by_contra! h
  have hs : valueSpan (first (value b) 10) ≤ span ℚ (Set.range v) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change value b i.val ∈ _
    by_cases h0 : i.val = 0
    · rw [h0,show value b 0 = 1 by simp [value]]
      exact subset_span ⟨1,rfl⟩
    by_cases h1 : i.val = 1
    · rw [h1];exact subset_span ⟨0,rfl⟩
    by_contra hn
    exact h i.val (by omega) (by omega) (hv.finCons hn)
  let _ := Module.Finite.span_of_finite ℚ (Set.finite_range v)
  have hh' : rho (value b) 10 ≤ 2 :=
    (Submodule.finrank_mono hs).trans (by
      apply (finrank_span_le_card (R:=ℚ) (Set.range v)).trans
      rw [Set.toFinset_card]; simpa using Fintype.card_range_le v)
  omega

end HigherLucas
