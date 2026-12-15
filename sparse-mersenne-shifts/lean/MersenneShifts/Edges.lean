module
public import MersenneShifts.Trace
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

variable {x : ℝ} {u v : Word} {n l q j i k a b : ℕ} {S : Finset ℕ}

def shifts (u : Word) (j n : ℕ) := (Icc j n).filter fun d => 1 < u d

theorem shift_bound (he : ∀ d < j, u d = v d) (hv : v j = 1) (hj : j ≤ n) :
    count v j + (shifts u j n).card ≤ count u n := by
  let s := (range (j+1)).filter fun d => 1 < v d
  have h1 : ∀ d ∈ s, d < j := by
    intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    have := mem_range.mp hd
    exact lt_of_le_of_ne (by omega) (fun e => by rw [e,hv] at h; exact lt_irrefl _ h)
  have h2 : Disjoint s (shifts u j n) := by
    apply disjoint_left.mpr
    intro d hd hd'
    exact (h1 d hd).not_ge (mem_Icc.mp (mem_filter.mp hd').1).1
  change s.card + _ ≤ _
  rw [← card_union_of_disjoint h2]
  apply card_le_card
  intro d hd
  apply mem_filter.mpr
  rcases mem_union.mp hd with hl|hr
  · have := h1 d hl
    exact ⟨mem_range.mpr (by omega),by rw [he d this]; exact (mem_filter.mp hl).2⟩
  obtain ⟨hh,h⟩ := mem_filter.mp hr
  exact ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hh).2),h⟩

structure Side (x : ℝ) (u : Word) (S : Finset ℕ) (j q n : ℕ) : Prop where
  chain : Chain x u q n
  old : Ready x u q
  size : 5 ≤ q
  low : j ≤ q
  high : q+2 ≤ 2*j
  marked : shifts u j n ⊆ S

theorem Side.plain (h : Side x u S j q n) (hi : j ≤ i) (hi' : i ≤ n) (hs : i ∉ S) :
    Binary.plain (u i) := by
  rcases h.chain.ready.alphabet _ hi' with h0|h1|h4
  · exact .inl h0
  · exact .inr h1
  exact (hs (h.marked (mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,hi'⟩,by rw [h4]; norm_num⟩))).elim

theorem Side.inside (h : Side x u S j q n) (hi : 2*j ≤ i) (hi' : i ≤ n)
    (he : i ∉ choices x u j n) (hu : u i = 1) :
    ∃ a ∈ S, q < a ∧ a < i ∧ i+2 < 2*a ∧ ∀ d, a < d → d ≤ i+1 → u d = 1 := by
  have hq := h.size
  have h0 := h.low
  have h1 := h.high
  by_cases ha : ∀ a, q < a → a < i → 1 < u a → 2*a ≤ i+2
  · exact (he (mem_choices.mpr ⟨⟨by omega,hi'⟩,
      h.chain.available (by omega) hi' hu hq ha h.old.legal⟩)).elim
  push Not at ha
  obtain ⟨a,ha,ha',hc,hg⟩ := ha
  have hf := (h.chain.full a ha (by omega) hc).2
  exact ⟨a,h.marked (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hc⟩),
    ha,ha',hg,fun d hd hd' => hf d hd (by omega)⟩

theorem Side.edge (h : Side x u S j q n) (hi : 2*j ≤ i) (hi' : i < n)
    (hs : i ∉ S) (hs' : i+1 ∉ S) (he : i ∉ choices x u j n) (he' : i+1 ∉ choices x u j n) :
    u (i+1) = u i := by
  rcases h.plain (by omega) hi'.le hs with h0|h1
  · rcases h.plain (by omega) hi' hs' with h0'|h1'
    · rw [h0,h0']
    obtain ⟨a,ha,_,ha',_,hf⟩ := h.inside (by omega) hi' he' h1'
    have hne : a ≠ i := fun e => hs (e ▸ ha)
    linarith [hf i (by omega) (by omega)]
  obtain ⟨_,_,_,ha,_,hf⟩ := h.inside hi hi'.le he h1
  rw [h1]
  exact hf _ (by omega) le_rfl

theorem Side.omitted (h : Side x u S j q n) (hi : 2*j ≤ i) (hik : i ≤ k) (hk : k ≤ n)
    (hs : ∀ d, i ≤ d → d ≤ k → d ∉ S) (he : k ∉ choices x u j n) (hu : u i ≠ 1) :
    u k = 0 := by
  rcases h.plain (by omega) hk (hs k hik le_rfl) with h0|h1
  · exact h0
  obtain ⟨a,ha,_,ha',_,hf⟩ := h.inside (by omega) hk he h1
  have : a < i := lt_of_not_ge (fun e => hs a e ha'.le ha)
  exact (hu (hf i this (by omega))).elim

end MersenneShifts.Stages.Binary
