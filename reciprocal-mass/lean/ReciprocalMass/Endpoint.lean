module

public import ReciprocalMass.LiftCost
public import ReciprocalMass.Restricted

@[expose] public section
noncomputable section
namespace ReciprocalMass
open Finset Real Filter
open scoped Classical Topology

namespace Scale

variable {ι : Type} (S : Finset ι) (f w : ι → ℝ)

/-- Mass in a half-open interval of the log-log axis. -/
def strip (y u : ℝ) : ℝ :=
  ∑ i ∈ S, if y ≤ f i ∧ f i < u then w i else 0

def before (t : ℝ) : ℝ := ∑ i ∈ S, if f i < t then w i else 0

theorem strip_eq {y u : ℝ} (hy : y ≤ u) :
    strip S f w y u = before S f w u - before S f w y := by
  rw [strip,before,before,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> grind

theorem strip_nn (hw : ∀ i ∈ S, 0 ≤ w i) (y u : ℝ) :
    0 ≤ strip S f w y u := by
  apply sum_nonneg
  intro i hi
  split
  · exact hw i hi
  · exact le_rfl

theorem endpoint {t : ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) (ht : ∑ i ∈ S, w i ≤ t/4) :
    ∃ u : ℝ, t/2 ≤ u ∧ u ≤ t ∧ ∀ y ≤ u, strip S f w y u ≤ u-y := by
  let D := insert t ((S.image f).filter (· ≤ t))
  have hmem : t ∈ D := mem_insert_self ..
  have ht' : 0 ≤ t := by linarith [sum_nonneg hw]
  obtain ⟨u,hu,hmax⟩ := exists_max_image D (fun x => x - before S f w x) ⟨t,hmem⟩
  have hut : u ≤ t := by
    rcases mem_insert.mp hu with h | h
    · exact h.le
    · exact (mem_filter.mp h).2
  have hp : 0 ≤ before S f w u := sum_nonneg fun i hi => by
    split
    · exact hw i hi
    · exact le_rfl
  have hq : before S f w t ≤ ∑ i ∈ S, w i := sum_le_sum fun i hi => by
    split
    · exact le_rfl
    · exact hw i hi
  refine ⟨u,by linarith [hmax t hmem],hut,fun y hy => ?_⟩
  let E := D.filter (y ≤ ·)
  have hn : E.Nonempty := ⟨u,mem_filter.mpr ⟨hu,hy⟩⟩
  let z := E.min' hn
  have hz : z ∈ E := E.min'_mem hn
  obtain ⟨hzD,hyz⟩ := mem_filter.mp hz
  have hzu : z ≤ u := E.min'_le _ (mem_filter.mpr ⟨hu,hy⟩)
  have he : before S f w y = before S f w z := by
    refine sum_congr rfl fun i hi => ?_
    by_cases hf : f i < y
    · rw [ite_eq_left hf,ite_eq_left (hf.trans_le hyz)]
    have hz' : z ≤ f i := by
      by_contra! h
      have hh : f i ∈ D := mem_insert_of_mem (mem_filter.mpr
        ⟨mem_image_of_mem f hi,h.le.trans (hzu.trans hut)⟩)
      exact (not_le_of_gt h) (E.min'_le _ (mem_filter.mpr ⟨hh,le_of_not_gt hf⟩))
    rw [ite_eq_right hf,ite_eq_right (not_lt.mpr hz')]
  rw [strip_eq _ _ _ hy,he]
  linarith [hmax z hzD]

theorem strip_div (y u L : ℝ) :
    strip S f (fun i => w i / L) y u = strip S f w y u / L := by
  rw [strip,strip,sum_div]
  apply sum_congr rfl
  intro i _
  split <;> simp

variable {κ : Type} (S' : Finset κ) (f' w' : κ → ℝ)

theorem strip_sum (u y : ℝ) :
    strip (S.disjSum S') (Sum.elim f f') (Sum.elim w w') y u =
    strip S f w y u + strip S' f' w' y u := by
  simp only [strip,sum_disjSum,Sum.elim_inl,Sum.elim_inr]
  rfl

theorem strip_shift (y u B : ℝ) :
    strip S (fun i => f i+B) w y u = strip S f w (y-B) (u-B) := by
  apply sum_congr rfl
  intro i _
  simp only [sub_le_iff_le_add,lt_sub_iff_add_lt]

end Scale
end ReciprocalMass
