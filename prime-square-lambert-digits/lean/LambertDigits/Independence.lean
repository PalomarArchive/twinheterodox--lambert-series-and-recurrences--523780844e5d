module

public import LambertDigits.Coprime

@[expose] public section
noncomputable section
namespace LambertDigits
open Finset Filter MeasureTheory

theorem joint_mod (D : Set ℕ) (hd : Sparse D) (v u : ℕ) (S : Finset ℕ) (hs : ↑S ⊆ D)
    (he : ∀ d ∈ S, v ≡ u [MOD d]) : v ≡ u [MOD ∏ d ∈ S, d] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert i S hi ih =>
    have hs' : (S:Set ℕ) ⊆ D := fun d h => hs (mem_insert_of_mem h)
    have hc : Nat.Coprime i (∏ d ∈ S, d) := Nat.Coprime.prod_right
      fun d h => hd.2.2.1 (hs (mem_insert_self _ _)) (hs' h) (by rintro rfl;exact hi h)
    rw [prod_insert hi,← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨he _ (mem_insert_self _ _),ih hs' (fun d h => he d (mem_insert_of_mem h))⟩

theorem independent_residues (D : Set ℕ) (hd : Sparse D) (S : Finset ℕ) (hs : ↑S ⊆ D)
    (r : ℕ → ℕ) (hr : ∀ d ∈ S, r d < d) :
    uniform.real {x | ∀ d ∈ S, residue d x = r d} = 1 / ((∏ d ∈ S, d : ℕ):ℝ) := by
  let M := ∏ d ∈ S, d
  have hpos : ∀ i ∈ S, 0 < i := fun i hi => (hr i hi).trans_le' (Nat.zero_le _)
  have hp : 0 < M := prod_pos hpos
  have ht : (S:Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun _ hi _ hj hne => hd.2.2.1 (hs hi) (hs hj) hne
  let u := Nat.chineseRemainderOfFinset r id S (fun d hh => (hpos d hh).ne') ht
  have hu : u.val < M := Nat.chineseRemainderOfFinset_lt_prod r id _ ht
  have hl : ∀ x d, d ∈ S → (residue d x = r d ↔ residue M x ≡ u.val [MOD d]) := by
    intro x d hh
    have hz : u.val%d = r d%d := u.property d hh
    rw [Nat.ModEq,hz,Nat.mod_eq_of_lt (hr d hh),compatible_mod d M (hpos d hh) hp
      (dvd_prod_of_mem (fun i => i) hh)]
  have he : {x | ∀ d ∈ S, residue d x = r d} = {x | residue M x = u.val} := by
    ext x
    constructor
    · exact fun hx => (joint_mod D hd _ _ S hs (fun d hh => (hl x d hh).mp (hx d hh))).eq_of_lt_of_lt
        (residue_lt M hp x) hu
    intro hx d hh
    exact (hl x d hh).mpr (congrArg (· % d) hx)
  have hm : MeasurableSet {x | residue M x = u.val} :=
    measurableSet_eq_fun (continuous_residue M).measurable measurable_const
  rw [he,← integral_indicator_one hm]
  simp only [Set.indicator,Set.mem_ofPred_eq,Pi.one_apply]
  rw [integrate_residue M hp (fun i => if i = u.val then (1:ℝ) else 0),
    sum_ite_eq' (range M) u.val (fun _ => (1:ℝ)),ite_eq_left (mem_range.mpr hu)]

end LambertDigits
