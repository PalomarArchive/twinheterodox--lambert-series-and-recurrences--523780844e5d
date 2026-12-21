module

public import RareRepeats.RepeatPath

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

def Endless (b : ℕ → Bool) := ∀ l, ∃ i, l < i ∧ b i = true

theorem ended {b : ℕ → Bool} {h : ℕ} (he : ∀ i, h < i → b i = false) :
    subsum b = partialSum b h := by
  unfold subsum
  rw [← (summ b).sum_add_tsum_nat_add (h+1)]
  have hh : ∀ i : ℕ, digit b (i+(h+1)) = 0 :=
    fun i => by simp [digit,he _ (by omega : h < i+(h+1))]
  simp [hh,partialSum]

namespace Path.Walk
variable {d : ℕ} {L : ℕ → Prop} {x : ℝ} (w : Walk (repeatPlan d L) x) {i j : ℕ}

theorem copy (c : w.Clear) (hi : w.b i = true) : w.a i = true ∧ L i := by
  have hip := w.pos c hi
  obtain ⟨n,rfl⟩ := w.index c hi
  have hn := w.mark hip.ne'
  have ht : Jump d (w.k n) (w.h (n+1)) ∧ (w.step n).a (w.k n) = true := hn.2.2.2
  exact ⟨(w.new_a hip.ne' (ht.1.gap hip).le).trans ht.2,hn.2.2.1⟩

theorem copy_jump (c : w.Clear) (hi : w.b i = true) (hj : w.b j = true) (hij : i < j) :
    Jump d i j := by
  have hip := w.pos c hi
  have hjp := w.pos c hj
  obtain ⟨n,rfl⟩ := w.index c hi
  obtain ⟨m,rfl⟩ := w.index c hj
  have hn := w.mark hip.ne'
  have ht : Jump d (w.k n) (w.h (n+1)) ∧ (w.step n).a (w.k n) = true := hn.2.2.2
  have hm := (edge_ge _).trans_lt (w.mark hjp.ne').1
  have hnm : n+1 ≤ m := w.order hip.ne' hjp.ne' hij
  exact ht.1.mono le_rfl ((w.increasing.monotone hnm).trans hm.le)

theorem repeat_eq : x = subsum w.a + subsum w.b := by
  exact w.limit (by simp [repeatPlan,RareRepeats.w]) conv

theorem forever (c : w.Clear) : Endless w.a := by
  unfold Endless
  by_contra! he
  obtain ⟨l,hl⟩ := he
  have ha : ∀ i, w.h l < i → w.a i = false :=
    fun i hi => by simpa using hl i ((w.bound l).trans_lt hi)
  have hb (i) (hi : edge (w.h l) < i) : w.b i = false := by
    have hw := ha i ((edge_ge _).trans_lt hi)
    exact Bool.eq_false_iff.mpr fun h => Bool.false_ne_true (hw.symm.trans (w.copy c h).1)
  have hx := w.repeat_eq
  rw [ended ha,ended hb] at hx
  have hz : tab (repeatPlan d L).charge w.b (edge (w.h l)) =
      partialSum w.b (edge (w.h l)) := cost_prefix _ _
  have hp := (w.amount l).1
  rw [hz] at hp
  linarith

end Path.Walk
end RareRepeats
