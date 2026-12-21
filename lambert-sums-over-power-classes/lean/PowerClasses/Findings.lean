module

public import PowerClasses.Deletions
public import PowerClasses.LongBound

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

/-- The power saving of the abstract, with a longer cutoff than in Theorem 3(ii). -/
theorem long_search {C : ℝ} (H : LargeSieve C) (hc : 1 ≤ C) {b r : ℕ}
    (hb : 2 ≤ b) (hr : 0 < r) {a : ℕ → ℤ} (ha : Bounded a)
    (hu : {n | a n ≠ 0}.Infinite) (hv : RationalValue b a) :
    let c := (1:ℝ)/(10000000*(↑(r*b:ℕ):ℝ))
    ∀ᶠ Z : ℝ in atTop,
      ((few a r Z (Z^(Z^(5*c))) (Z^c)).card:ℝ) < Z^(1-c) := by
  obtain ⟨f,⟨d⟩,he⟩ := Modular.transfer hb hr ha hu hv
  rw [he]
  exact d.extended_bound H hc

/-- Independence for disjoint nonempty colors after subpower edits. -/
theorem color_independence {C : ℝ} (H : LargeSieve C) (hc : 1 ≤ C) {b r : ℕ}
    (hb : 2 ≤ b) (hr : 0 < r) : Colors b r := by
  exact colored hb hr (polynomial_search H hc hb hr)

/-- Positive powers and preservation of independence for both signs. -/
theorem edit_independence {C : ℝ} (H : LargeSieve C) (hc : 1 ≤ C) {b r : ℕ}
    (hb : 2 ≤ b) (hr : 0 < r) {A B : ℕ → Bool} (ha : Classes A r)
    (he : Sparse fun n => B n ≠ A n) : Positive b B ∧ (Joint b A → Joint b B) := by
  have h := polynomial_search H hc hb hr
  exact ⟨positive_powers hb hr h ha he,from_old hb hr h ha he⟩

/-- Exact dependence criterion for unions of whole classes. -/
theorem sign_criterion {C : ℝ} (H : LargeSieve C) (hc : 1 ≤ C) {b r : ℕ}
    (hb : 2 ≤ b) (hr : 0 < r) {A : ℕ → Bool} (ha : Classes A r) :
    ¬Joint b A ↔ Exceptional A r := by
  exact criterion hb hr (polynomial_search H hc hb hr) ha

/-- Changing the perfect powers on a finite set of odd parts. -/
theorem edited_powers {C : ℝ} (H : LargeSieve C) (hc : 1 ≤ C) {b r : ℕ}
    (hb : 2 ≤ b) (hr : 0 < r) {B : ℕ → Bool} {S : Finset ℕ}
    (he : Restricted (powers r) B S) : Joint b B ↔ Changing B r := by
  exact restricted_iff hb hr (polynomial_search H hc hb hr)
    (powers_classes hr) (powers_mask hr) he

/-- Deletions among the powers of two. -/
theorem ray_deletion {C : ℝ} (H : LargeSieve C) (hc : 1 ≤ C) {b : ℕ}
    (hb : 2 ≤ b) {B : ℕ → Bool} (he : OffRay B) : Joint b B ↔ Repeats B := by
  exact deleted hb (polynomial_search H hc hb one_pos) he

end PowerClasses
