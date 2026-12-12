module

public import HigherLucas.Scale
public import HigherLucas.Triple

@[expose] public section
noncomputable section
namespace HigherLucas
open Real Filter Finset


open scoped goldenRatio

/-- The lower limit formulated by eventual inequalities along A = 2m+1. -/
theorem asymptotic (b : ℝ) (hb : 1 < b) (t : ℕ) (ht : (t:ℝ) = b+b⁻¹)
    (hf : Family b) (c : ℝ) (hc : c < π/√(π^2+24)) :
    ∀ᶠ m : ℕ in atTop, c < (rho (value b) m:ℝ) / √(2*(m:ℝ)+1) := by
  filter_upwards [asymp_gap c hc] with m hm
  change c < (rho (value b) m:ℝ) / scale m
  rw [lt_div_iff₀ (scale_pos m)]
  by_cases h : c < 0
  · exact (mul_neg_of_neg_of_pos h (scale_pos m)).trans_le (Nat.cast_nonneg _)
  have hh := cost_pos m (index m)
  have hd := lt_of_le_of_lt (mul_nonneg (mul_nonneg (le_of_not_gt h) (scale_pos m).le)
    hh.le) hm.2.2
  have hr := rank_bound b hb t ht m _ (hf m _ hm.1 hm.2.1) hd
  exact ((lt_div_iff₀ hh).mpr hm.2.2).trans_le (by linarith)

theorem infinite (b : ℝ) (hb : 1 < b) (t : ℕ) (ht : (t:ℝ) = b+b⁻¹)
    (hf : Family b) : ¬ Module.Finite ℚ (valueSpan (value b)) := by
  intro hfin
  let c := π/√(π^2+24)/2
  have hp : 0 < π/√(π^2+24) := by positivity
  have hc : 0 < c := half_pos hp
  let d := Module.finrank ℚ (valueSpan (value b))
  obtain ⟨m,hm,hl⟩ := ((asymptotic b hb t ht hf c (half_lt_self hp)).and
    ((scale_top.const_mul_atTop hc).eventually (eventually_gt_atTop (d:ℝ)))).exists
  have hle : rho (value b) m ≤ d :=
    Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨i,rfl⟩;exact ⟨i.val,rfl⟩))
  exact (not_lt_of_ge (Nat.cast_le.mpr hle : (rho (value b) m:ℝ) ≤ d))
    (lt_trans hl ((lt_div_iff₀ (scale_pos m)).mp hm))

theorem stride_value (a : ℕ) : lucasValue a = value (φ^(2*a)) := by
  funext j
  unfold lucasValue value
  split
  · rfl
  refine tsum_congr fun i ↦ ?_
  rw [WeightedLucas.binet,show 2*a*(i+1)=2*(a*(i+1)) by ring,
    WeightedLucas.even_conj,← mul_assoc,pow_mul]

theorem lucas (a : ℕ) (ha : 1 ≤ a) (hf : Family (φ^(2*a))) :
    (∃ j : ℕ, 2 ≤ j ∧ j ≤ 10 ∧ LinearIndependent ℚ ![lucasValue a j,lucasValue a 1,(1:ℝ)]) ∧
    ¬ Module.Finite ℚ (valueSpan (lucasValue a)) := by
  have hb : 1 < φ^(2*a) := one_lt_pow₀ one_lt_goldenRatio (by omega)
  have h := WeightedLucas.binet (2*a)
  rw [WeightedLucas.even_conj] at h
  rw [stride_value]
  exact ⟨triple _ hb _ h (hf 10 3 (by decide) (by decide)),infinite _ hb _ h hf⟩

end HigherLucas
