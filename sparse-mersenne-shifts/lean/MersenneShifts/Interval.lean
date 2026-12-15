module
public import MersenneShifts.Unique

@[expose] public section
noncomputable section
namespace MersenneShifts

/-- Lemma 6. The entire interval of possible continuations forces the same prefix. -/
theorem forced_prefix {s : ℕ} (hs : 5 ≤ s) {y : ℝ}
    (hl : 2*z (2*s) ≤ y) (hu : y ≤ ordinary (2*s-1)) :
    let x := value s 4 + tail s - tail (2*s-2) + y
    2*z s ≤ x ∧ x ≤ ordinary (s-1) ∧ ∀ u : ℕ → ℝ, Admissible x u →
      (∀ j, j < s → u j = 0) ∧ u s = 4 ∧ (∀ j, s < j → j ≤ 2*s-2 → u j = 1) ∧
      u (2*s-1) = 0 ∧ (∑' i, value (i+2*s) (u (i+2*s))) = y := by
  intro x
  have hx : x = piece s + y := rfl
  obtain ⟨ha,hb⟩ := excess_bounds hs
  unfold excess at ha hb
  unfold width at hb
  have hmax : x ≤ ordinary (s-1) := by linarith
  refine ⟨by linarith, hmax, ?_⟩
  intro u h
  have h0 := initial_below hs hmax h
  have ht := (h0 s le_rfl).1.trans hx
  have hm := block_middle h hs hl ht
  refine ⟨fun j hj => (h0 j hj.le).2 hj, block_first h hs hl ht,
    fun j hj hj' => (hm j hj.le hj').2 hj, ?_⟩
  have he := (hm (2*s-2) (by omega) le_rfl).1
  rw [show 2*s-2+1 = 2*s-1 by omega, sub_self, zero_add] at he
  obtain ⟨hskip,hrest⟩ := must_skip h (he.le.trans hu)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*s),he] at hrest
  exact ⟨hskip,hrest⟩

end MersenneShifts
