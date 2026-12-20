module
public import FixedShifts.Threshold

@[expose] public section
noncomputable section
namespace FixedShifts
open Filter Finset

/-- Every sufficiently late halving has an infinite representation. -/
def represents (E : ℕ → Bool) (x : ℚ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ D, {i | D i = true}.Infinite ∧ subsum E D = (x:ℝ)/(↑(2:ℕ):ℝ)^m

namespace Screen

theorem sufficient (hir : Irrational (∑' a, weight ordinary a)) (x : ℚ) :
    ∃ b : ℕ, ∀ F : Schedule, (∀ᶠ i in atTop, b ≤ F.K i) → 0 < x → represents F.pattern x := by
  by_cases hx : 0 < x
  · obtain ⟨a,q,hp,hq,he⟩ := normalize x hx
    obtain ⟨b,hb⟩ := pattern_no hir q
    refine ⟨b,fun F h _ => ?_⟩
    obtain ⟨l,hl⟩ := eventually_atTop.mp (hb F h)
    filter_upwards [eventually_ge_atTop (l+a)] with m hm
    rw [Nat.cast_ofNat, he m (by omega)]
    exact expanding (m:=m-a) (by positivity) (div_le_div_of_nonneg_right hq (by positivity))
      (hl _ (by omega))
  exact ⟨0,fun _ _ h => (hx h).elim⟩

end Screen

/-- A single list works for all positive rationals. The only external theorem is
Erdős's irrationality of the complete Lambert series at base two. -/
theorem all_rationals (hir : Irrational (∑' a, weight ordinary a)) (b : ℕ)
    (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) :
    ∃ E : ℕ → Bool, (∀ i < b, E i = false) ∧ light E ∧
      (∀ᶠ N in atTop, (#(through E N):ℝ) ≤ g N * Nat.log 2 N) ∧
      ∀ x : ℚ, 0 < x → represents E x := by
  obtain ⟨F,hb,ht,hg'⟩ := Screen.vary g hg b
  refine ⟨F.pattern,fun i hi => F.untouched (hi.trans_le hb),F.light_pattern,hg',fun x => ?_⟩
  obtain ⟨k,hk⟩ := Screen.sufficient hir x
  exact hk F (ht.eventually (eventually_ge_atTop k))

/-- A prescribed finite set of targets permits a logarithmic bound. -/
theorem finite_list (hir : Irrational (∑' a, weight ordinary a)) (b : ℕ) (s : Finset ℚ) :
    ∃ (E : ℕ → Bool) (C : ℕ), (∀ i < b, E i = false) ∧ light E ∧
      (∀ N, #(through E N) ≤ C * Nat.log 2 N) ∧
      ∀ x ∈ s, 0 < x → represents E x := by
  choose k hk using Screen.sufficient hir
  obtain ⟨F,hb,ht,C'⟩ := Screen.fixed (2000 + s.sup k) b (by omega)
  refine ⟨F.pattern,_,fun i hi => F.untouched (hi.trans_le hb),F.light_pattern,C',?_⟩
  intro x hx
  exact hk x F (Eventually.of_forall fun i =>
    (le_sup (f:=k) hx).trans ((Nat.le_add_left _ 2000).trans (ht i).ge))

end FixedShifts
