module

public import RareRepeats.SparseDigits

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Path.Walk
variable {L : ℕ → Prop} {x : ℝ} {d : ℕ}
variable (v : Walk (binaryPlan d L) x)

theorem binary_eq (c : v.Clear) : subsum v.a = x + total q v.b := by
  have hz : v.b 0 = false := c _ (Nat.zero_le _)
  have ht : Summable feeQ := by
    apply (qsum.neg.indicator {i | i ≠ 0}).congr
    intro i
    by_cases h : i = 0 <;> simp [feeQ,h,Set.indicator]
  have hu := v.limit (by simp [binaryPlan,feeQ]) ht
  have he : Path.take (binaryPlan d L).charge v.b = fun i => -Path.take q v.b i := by
    funext i
    by_cases h : i = 0
    · simp [Path.take,h,hz]
    change (if v.b i then feeQ i else 0) = -(if v.b i then q i else 0)
    by_cases hb : v.b i = true <;> simp [hb,feeQ,h]
  rw [he,tsum_neg] at hu
  unfold total
  linarith

theorem binary_expansion (c : v.Clear) (hx : Clears (2^(edge (v.h 0))) x) :
    Expansion x v.b (edge (v.h 0)) :=
  ⟨c,v.infinitely trivial,v.desert trivial c,hx⟩

theorem binary_results (ho : ThinObstruction) (c : v.Clear) (hx : Clears (2^(edge (v.h 0))) x) :
    Endless v.a ∧ Liouville (subsum v.a) ∧ SparseDigits L (subsum v.a) ∧ ¬Thin v.a := by
  have he := v.binary_expansion c hx
  have hl (i) (hi : v.b i = true) : L i := by
    obtain ⟨n,rfl⟩ := v.index c hi
    exact (v.mark (v.occurs trivial n)).2.2.1
  have ht : Liouville (subsum v.a) := by
    rw [v.binary_eq c]
    exact approximate weight_q qsum (c 0 (Nat.zero_le _)) he.endless
      (fun _ _ hi hj => v.spacing c hi hj) he.gap _ ⟨_,by positivity,hx⟩
  exact ⟨must_continue ht,ht,by rw [v.binary_eq c];exact he.sparse (v.rare c) hl,
    he.mass ho (v.binary_eq c) ht.irrational⟩

end Path.Walk

open RareRepeats.Path

theorem mesh_start (s : ℝ) (n : ℕ) :
    ∃ x : ℝ, Clears (2^(edge n)) x ∧ Live n (x-s) := by
  let z := ⌊s * 2^(edge n)⌋ + 1
  let x := (z:ℝ) / 2^(edge n)
  have he : (2:ℝ)^(edge n) * x = z := by unfold x;field_simp
  have hu : s * 2^(edge n) < z := by unfold z;push_cast;exact Int.lt_floor_add_one _
  have hl : (z:ℝ) ≤ s * 2^(edge n)+1 := by
    unfold z;push_cast;exact add_le_add_left (Int.floor_le _) _
  refine ⟨x,⟨z,by push_cast;exact he⟩,sub_pos.mpr ?_,?_⟩
  · exact (lt_div_iff₀ (by positivity)).mpr hu
  apply le_trans _ ((qm (edge_ge n)).trans (rgt n).le)
  rw [qi,le_div_iff₀ (by positivity)]
  linarith

end RareRepeats
