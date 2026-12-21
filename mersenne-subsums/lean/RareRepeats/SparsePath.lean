module

public import RareRepeats.Tower

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Path.Walk
variable {P : Plan} {x : ℝ} (w : Walk P x) {n m i j : ℕ}

def Clear := ∀ i ≤ edge (w.h 0), w.b i = false

theorem index (c : w.Clear) (hi : w.b i = true) : ∃ n, w.k n = i := by
  refine w.find (lt_of_not_ge ?_) hi
  intro h
  rw [c i h] at hi
  contradiction

theorem pos (c : w.Clear) (hi : w.b i = true) : 0 < i := by
  by_contra! h
  rw [c i (by omega)] at hi
  contradiction

theorem rare (c : w.Clear) : Rare w.b := by
  refine ⟨P.d,fun X => ?_⟩
  let J := P.d*(Nat.log 2 (Nat.log 2 X)+1)
  have he : (Finset.Ioc 0 X).filter (fun i => w.b i = true) ⊆ (range J).image w.k := by
    intro i hi
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    obtain ⟨n,rfl⟩ := w.index c ht
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    have h1 := (edge_ge _).trans_lt (w.mark hl.ne').1
    have h2 := hu.trans_lt (w.over X)
    exact mem_image.mpr ⟨n,mem_range.mpr (w.increasing.lt_iff_lt.mp (h1.trans h2)),rfl⟩
  exact (card_le_card he).trans (card_image_le.trans (card_range _).le)

theorem ordered (hn : w.k n ≠ 0) (hm : w.k m ≠ 0) (h : n < m) :
    w.k n ≤ edge (w.h m) ∧ w.k n < w.k m :=
  have hh := (w.mark hn).2.1.trans (edge_mono (w.increasing.monotone (show n+1 ≤ m from h)))
  ⟨hh,hh.trans_lt (w.mark hm).1⟩

theorem order (hn : w.k n ≠ 0) (hm : w.k m ≠ 0) (h : w.k n < w.k m) : n < m := by
  rcases lt_trichotomy n m with h'|h'|h'
  · exact h'
  · subst m;omega
  exact False.elim (h.not_ge (w.ordered hm hn h').2.le)

theorem spacing (c : w.Clear) (hi : w.b i = true) (hj : w.b j = true) (h : i < j) :
    100*i ≤ 97*j := by
  have ip := w.pos c hi
  obtain ⟨n,rfl⟩ := w.index c hi
  obtain ⟨m,rfl⟩ := w.index c hj
  have p := ip.ne'
  have q := (ip.trans h).ne'
  have hx := (w.ordered p q (w.order p q h)).1
  have hy : 120*w.h m ≤ 100*w.k m := ((w.step m).mark.resolve_left (fun e => q e.1)).1
  unfold edge at hx
  omega

end Path.Walk
end RareRepeats
