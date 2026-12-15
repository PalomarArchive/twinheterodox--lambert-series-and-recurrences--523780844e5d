module
public import MersenneShifts.Construction
public import MersenneShifts.Obstruction

@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts

/-- Theorem 1(i), with every alternative shift in [11/3,4]. -/
theorem doubling {x b : ℝ} (hx : (0 < x ∧ x ≤ tail 3) ∨ x = 1/2)
    (lo : 11/3 ≤ b) (hi : b ≤ 4) :
    ∃ u : ℕ → ℝ, Expansion x u ∧ (∀ n, u n = 0 ∨ u n = 1 ∨ u n = b) ∧ Doubles u := by
  refine ⟨_, construction lo hi hx, fun n => ?_, spacing lo hi hx⟩
  rcases options b x n with ho|⟨ho,_⟩|⟨ho,_⟩
  · exact Or.inl ho
  · exact Or.inr (Or.inl ho)
  · exact Or.inr (Or.inr ho)

theorem small_gap {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, 0 < gap n ∧ gap n ≤ ε := by
  filter_upwards [eventually_ge_atTop 1,
    zlim.eventually (gt_mem_nhds (half_pos he))] with n hn hz
  change z n < ε / 2 at hz
  have h := gap_bounds hn
  constructor
  · exact lt_of_lt_of_le (by have := zp n; positivity) h.1
  · linarith [(ord_bounds hn).2,h.2]

/-- Theorem 2(ii). The upper bound on shifts is allowed to be real. -/
theorem doubling_threshold {B : ℝ} (hB : 1 ≤ B) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, 0 < x → x ≤ ε →
      ∃ u : ℕ → ℝ, Expansion x u ∧ (∀ j, u j ≤ B) ∧ Doubles u) ↔ 11/3 ≤ B := by
  constructor
  · rintro ⟨ε,he,h⟩
    by_contra! hl
    obtain ⟨n,⟨hp,hs⟩,hf⟩ := ((small_gap he).and (forbidden hB hl)).exists
    exact hf (h _ hp hs)
  · intro hl
    refine ⟨tail 3, lt_of_lt_of_le (by have := zp 3; positivity) (tail_bounds 3).1, ?_⟩
    intro x hx hx'
    obtain ⟨u,hu,hs,hd⟩ := doubling (Or.inl ⟨hx,hx'⟩) (b := 11/3) le_rfl (by norm_num)
    exact ⟨u,hu,fun n => by rcases hs n with h|h|h <;> linarith,hd⟩

end MersenneShifts
