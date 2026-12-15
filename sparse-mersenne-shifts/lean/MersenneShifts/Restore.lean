module
public import MersenneShifts.LargeJumps
public import MersenneShifts.Spacing
public import MersenneShifts.Counts
public import Mathlib.Data.Nat.Nth

@[expose] public section
open Filter Topology Asymptotics
noncomputable section
namespace MersenneShifts

def restoredTerm (u : ℕ → ℝ) (n : ℕ) : ℝ := if u n = 0 then 0 else ordinary n

def changeSet (u : ℕ → ℝ) := {n : ℕ | 1 < u n}

namespace Restoration
variable {u : ℕ → ℝ} {x : ℚ}
variable (he : Expansion (x:ℝ) u) (hu : ∀ i, u i = 0 ∨ u i = 1 ∨ u i = 4)

def loss (u : ℕ → ℝ) (n : ℕ) := if 1 < u n then correction n else 0

include hu in
theorem recover {y : ℝ} (h : HasSum (loss u) y) (he : Expansion (x:ℝ) u) :
    HasSum (restoredTerm u) ((x:ℝ) - y) := by
  apply (he.2.2.sub h).congr_fun
  intro i
  rcases hu i with hi|hi|hi <;> norm_num [restoredTerm,loss,correction,value,ordinary,hi]

include he hu in
theorem late {i : ℕ} (hi : 1 < u i) : 3 ≤ i := by
  have h4 : u i = 4 := by rcases hu i with h|h|h <;> linarith
  have hh := he.1 i
  rw [h4] at hh
  by_contra! hl
  have hb : (2:ℝ)^i ≤ 2^2 := pow_le_pow_right₀ (by norm_num) (by omega)
  rcases hh with h|h <;> linarith

include he hu in
theorem finite_result (hf : (changeSet u).Finite) :
    ∃ y : ℚ, HasSum (restoredTerm u) (y:ℝ) := by
  let S := hf.toFinset
  let f (i : ℕ) : ℚ := 3 / (4 * (A i:ℚ))
  have hy : HasSum (loss u) ((∑ i ∈ S, f i : ℚ):ℝ) := by
    rw [Rat.cast_sum]
    have hs : (∑ i ∈ S, (f i:ℝ)) = ∑ i ∈ S, loss u i := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hc : 1 < u i := hf.mem_toFinset.mp hi
      rw [loss,ite_eq_left hc, corr_eq (late he hu hc)]
      unfold f
      push_cast
      rfl
    rw [hs]
    exact hasSum_sum_of_ne_finset_zero (fun i hi => by
      have : ¬ 1 < u i := fun h => hi (hf.mem_toFinset.mpr h)
      simp [loss,this])
  exact ⟨x - ∑ i ∈ S, f i, by rw [Rat.cast_sub]; exact recover hu hy he⟩

include he hu in
theorem enumerate (hi : (changeSet u).Infinite) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 3 ≤ a i) ∧ (∀ i, 1 < u (a i)) ∧
      (∀ i, count u (a i) = i+1) ∧
      HasSum (restoredTerm u) ((x:ℝ) - ∑' i, correction (a i)) := by
  let p (i : ℕ) := 1 < u i
  have h : (Set.ofPred p).Infinite := hi
  let a := Nat.nth p
  have hm : StrictMono a := Nat.nth_strictMono h
  have hc (i : ℕ) : 1 < u (a i) := Nat.nth_mem_of_infinite h i
  have ha (i : ℕ) := late he hu (hc i)
  refine ⟨a,hm,ha,hc,?_,?_⟩
  · intro i
    simpa only [Nat.count_eq_card_filter_range,p,count,a] using Nat.count_nth_succ_of_infinite h i
  · apply recover hu _ he
    have hzero (i : ℕ) (hh : i ∉ Set.range a) : loss u i = 0 := by
      have hp : ¬ p i := fun hpi => hh ⟨Nat.count p i, Nat.nth_count hpi⟩
      exact ite_eq_right hp
    apply (hm.injective.hasSum_iff hzero).mp
    exact (summable_corr ha hm).hasSum.congr_fun (fun i => by simp [loss,hc i])

end Restoration
open Restoration

/-- Section 12. With infinitely many changes the spacing condition alone
implies irrationality of the restored sum. -/
theorem restore_spaced {x : ℚ} {u : ℕ → ℝ} (he : Expansion (x:ℝ) u)
    (hu : ∀ i, u i = 0 ∨ u i = 1 ∨ u i = 4) (hi : (changeSet u).Infinite)
    (sp : ∀ i j : ℕ, i < j → 1 < u i → 1 < u j → 2*i ≤ j+2) :
    ∃ y : ℝ, HasSum (restoredTerm u) y ∧ Irrational y := by
  obtain ⟨a,hm,ha,hc,_,hy⟩ := enumerate he hu hi
  exact ⟨_,hy,(spaced_correction ha (fun i =>
    sp _ _ (hm (Nat.lt_succ_self i)) (hc i) (hc _))).ratCast_sub x⟩

/-- Corollary 13. No spacing condition is needed. -/
theorem restore_sparse {x : ℚ} {u : ℕ → ℝ} (he : Expansion (x:ℝ) u)
    (hu : ∀ i, u i = 0 ∨ u i = 1 ∨ u i = 4)
    (hs : (fun X => (count u X:ℝ)) =o[atTop] (fun X => Real.log X)) :
    ((changeSet u).Finite → ∃ y : ℚ, HasSum (restoredTerm u) (y:ℝ)) ∧
    ((changeSet u).Infinite → ∃ y : ℝ, HasSum (restoredTerm u) y ∧ Liouville y) := by
  refine ⟨finite_result he hu,fun hi => ?_⟩
  obtain ⟨a,hm,ha,_,hn,hy⟩ := enumerate he hu hi
  refine ⟨_,hy,liouville_diff ha hm ?_ x⟩
  simpa only [Function.comp_def, hn, Nat.cast_add, Nat.cast_one] using hs.comp_tendsto hm.tendsto_atTop

end MersenneShifts
