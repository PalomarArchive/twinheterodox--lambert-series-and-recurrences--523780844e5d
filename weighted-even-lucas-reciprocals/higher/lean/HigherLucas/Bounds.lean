module

public import HigherLucas.Compare
public import WeightedLucas.Strides
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace HigherLucas
open Real IntermediateField Submodule


theorem first_pair (b : ℝ) (hb : 1 < b) (t : ℕ) (ht : (t:ℝ) = b+b⁻¹) :
    LinearIndependent ℚ ![value b 1, (1:ℝ)] := by
  obtain ⟨hi,hc⟩ := WeightedLucas.quadratic hb ht
  have h := WeightedLucas.exclusion b hi hb hc
  have he : value b 1 = WeightedLucas.beta b := by simp [value,WeightedLucas.beta]
  rw [he,linearIndependent_fin2]
  refine ⟨one_ne_zero,fun r hr ↦ h ?_⟩
  change r • (1:ℝ) = WeightedLucas.beta b at hr
  rw [← hr]
  exact ℚ⟮b⟯.toSubalgebra.toSubmodule.smul_mem r (one_mem ℚ⟮b⟯)

theorem cost_pos (m r : ℕ) : 0 < cost (2*m+1) r := by
  have hp : 0 < 6*((2:ℝ)*m+1)-2 := by linarith [(Nat.cast_nonneg (α:=ℝ) m)]
  unfold cost height
  positivity

lemma pair_rank (b : ℝ) (hb : 1 < b) (t : ℕ) (ht : (t:ℝ) = b+b⁻¹) (m : ℕ) (hm : 1 ≤ m) :
    2 ≤ rho (value b) m := by
  let v : Fin 2 → ℝ := ![value b 1,1]
  have hv : LinearIndependent ℚ v := first_pair b hb t ht
  have hs : span ℚ (Set.range v) ≤ valueSpan (first (value b) m) := by
    apply span_mono
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨⟨1, by omega⟩,rfl⟩
    · exact ⟨⟨0, by omega⟩,by simp [v,first,value]⟩
  let _ := Module.Finite.span_of_finite ℚ (Set.finite_range (first (value b) m))
  unfold valueSpan at hs
  have H := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hv,Fintype.card_fin] at H
  exact H

theorem rank_bound (b : ℝ) (hb : 1 < b) (t : ℕ) (ht : (t:ℝ) = b+b⁻¹)
    (m r : ℕ) (hr : 1 ≤ r) (hm : r ≤ m) :
    1 + decay (2*m+1) r / cost (2*m+1) r ≤ (rho (value b) m : ℝ) := by
  rcases le_or_gt (decay (2*m+1) r) (cost (2*m+1) r) with hc|hc
  · have h₀ := (div_le_one (cost_pos m r)).mpr hc
    have h₂ : (2:ℝ) ≤ rho (value b) m := by exact_mod_cast pair_rank b hb t ht m (hr.trans hm)
    linarith
  have h : Base b := ⟨hb, t, ht.symm⟩
  have H := comparison (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (by exact_mod_cast hr)
    (by rcases eq_or_lt_of_le hr with e|e
        · left; exact_mod_cast e.symm
        · right; exact_mod_cast e) hc
  exact (add_le_add_right H.2 1).trans (direct_rank h hr hm H.1)

theorem rank_three (b : ℝ) (hb : 1 < b) (t : ℕ) (ht : (t:ℝ) = b+b⁻¹) :
    3 ≤ rho (value b) 10 := by
  have hc := cost_pos 10 3
  have hd : cost (2*(10:ℕ)+1) (3:ℕ) < decay (2*(10:ℕ)+1) (3:ℕ) := by
    norm_num [cost,decay,height]
    field_simp
    nlinarith [pi_gt_d2]
  have h := rank_bound b hb t ht 10 3 (by decide) (by decide)
  have h' := (one_lt_div hc).mpr hd
  have : (2:ℝ) < rho (value b) 10 := by linarith
  exact_mod_cast this

end HigherLucas
