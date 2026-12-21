module

public import FormPrimes.Power.PolynomialBound

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open Filter

namespace Modular
variable {a : ℕ → ℤ} {b r : ℕ}

theorem transfer (hb : 2 ≤ b) (hr : 0 < r) (ha : Bounded a)
    (hu : {n | a n ≠ 0}.Infinite) (hv : RationalValue b a) :
    ∃ f : ℕ → ℤ, Nonempty (Data f b r) ∧ few a r = few f r := by
  obtain ⟨f,hf,hs,he,hw⟩ := whole_sequence hb ha hv
  have hm : Unbounded (support f) := by
    rw [hs]
    intro N
    by_contra! h
    apply hu
    apply (Set.finite_Iic N).subset
    intro n hn
    exact le_of_not_gt fun h' => h n h' hn
  refine ⟨f,Data.exists_of_whole hb hr hf hm hw,?_⟩
  funext Z Y u
  simp only [few,changes,ne_eq,he]

end Modular

/-- The polynomial search, with arbitrary exceptional proportion. -/
theorem polynomial_search {C : ℝ} (H : LargeSieve C) (hc : 1 ≤ C) {b r : ℕ}
    (hb : 2 ≤ b) (hr : 0 < r) : searchFor b r := by
  intro a ha hu hv
  obtain ⟨f,⟨d⟩,he⟩ := Modular.transfer hb hr ha hu hv
  unfold PolynomialSearch
  rw [he]
  exact d.polynomial H hc

end PowerClasses
