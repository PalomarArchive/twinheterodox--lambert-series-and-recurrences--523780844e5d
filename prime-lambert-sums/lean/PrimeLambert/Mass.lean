module

public import PrimeLambert.Weights
public import Mathlib.NumberTheory.SumPrimeReciprocals

@[expose] public section
noncomputable section
namespace PrimeLambert
open Real Finset Filter

/-- A diverging lower bound on any mass carried by the support suffices. -/
theorem mass_test (w : ℕ → ℤ) (J : ℝ) (hw : ∀ p, Nat.Prime p → |(w p : ℝ)| ≤ J)
    (f g : ℕ → ℝ) (hzero : ∀ p, f p ≠ 0 → p.Prime ∧ w p ≠ 0)
    (hg : Tendsto g atTop atTop) (η : ℝ) (hη : 0 < η)
    (h : ∀ᶠ x in atTop, η * g x ≤ ∑ p ∈ range (x+1), f p) :
    Irrational (series (fun p => (w p : ℝ))) := by
  apply infinite_support w J hw
  intro N
  by_contra hn
  have ht := hg.eventually (eventually_gt_atTop ((∑ p ∈ range (N+1), f p) / η))
  obtain ⟨x,hx,hg',hle⟩ := ((eventually_ge_atTop N).and (ht.and h)).exists
  have he : (∑ p ∈ range (N+1), f p) = ∑ p ∈ range (x+1), f p := by
    apply sum_subset (range_mono (Nat.succ_le_succ hx))
    intro p _ hp
    exact Classical.byContradiction fun hfp => hn ⟨p,by simp at hp; omega,hzero p hfp⟩
  rw [← he, mul_comm] at hle
  exact (not_lt_of_ge hle) ((div_lt_iff₀ hη).mp hg')

theorem positive_share (w : ℕ → ℤ) (J : ℝ) (hw : ∀ p, Nat.Prime p → |(w p : ℝ)| ≤ J)
    (η : ℝ) (hη : 0 < η)
    (h : ∀ᶠ x : ℕ in atTop,
      η * (∑ p ∈ range (x+1), if p.Prime then (1:ℝ) / p else 0) ≤
        ∑ p ∈ range (x+1), if p.Prime ∧ w p ≠ 0 then (1:ℝ) / p else 0) :
    Irrational (series (fun p => (w p : ℝ))) := by
  let f := fun p : ℕ => if p.Prime then (1:ℝ) / p else 0
  have hd : ¬ Summable f := by
    intro hs
    apply not_summable_one_div_on_primes
    exact hs.congr (fun p => by by_cases hp : Nat.Prime p <;> simp [Set.indicator, f, hp])
  have hg : Tendsto (fun x => ∑ p ∈ range x, f p) atTop atTop :=
    of_not_not ((summable_iff_not_tendsto_nat_atTop_of_nonneg
      (show ∀ p, 0 ≤ f p by intro p; unfold f; split <;> positivity)).not.mp hd)
  refine mass_test w J hw (fun p => if p.Prime ∧ w p ≠ 0 then (1:ℝ)/p else 0)
    _ ?_ (hg.comp (tendsto_add_atTop_nat 1)) η hη h
  intro p hp
  exact of_not_not fun hn => hp (ite_eq_right hn)

theorem square_mass (w : ℕ → ℤ) (J : ℝ) (hw : ∀ p, Nat.Prime p → |(w p : ℝ)| ≤ J)
    (η : ℝ) (hη : 0 < η)
    (h : ∀ᶠ x : ℕ in atTop, η * log (log x) ≤
      ∑ p ∈ range (x+1), if p.Prime then (w p : ℝ)^2 / p else 0) :
    Irrational (series (fun p => (w p : ℝ))) := by
  refine mass_test w J hw (fun p => if p.Prime then (w p : ℝ)^2/p else 0)
    _ ?_ (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) η hη h
  intro p hp
  by_cases he : p.Prime
  · exact ⟨he,fun hz => hp (by simp [hz])⟩
  exact (hp (ite_eq_right he)).elim

end PrimeLambert
