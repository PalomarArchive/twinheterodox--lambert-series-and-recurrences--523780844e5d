module
-- Adapted from twinheterodox/dirichlet-series at baff58e, even-beta-independence (Apache-2.0).

public import HigherLucas.Approximation
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-! Construct the fixed rational coordinates needed by the criterion.
The distinguished target value is 1, as in the application to beta values. -/

namespace HigherLucas

open Module

noncomputable def valueSpan {ι : Type*} (θ : ι → ℝ) : Submodule ℚ ℝ :=
  Submodule.span ℚ (Set.range θ)

def first (v : ℕ → ℝ) (m : ℕ) (j : Fin (m+1)) := v j.val

noncomputable def rho (v : ℕ → ℝ) (m : ℕ) := Module.finrank ℚ (valueSpan (first v m))

set_option maxHeartbeats 800000 in
theorem exists_integerCoordinates {ι : Type*} [Fintype ι] (θ : ι → ℝ)
    (zero : ι) (hzero : θ zero = 1) :
    ∃ d : ℕ, d + 1 = Module.finrank ℚ (valueSpan θ) ∧
      Nonempty (IntegerCoordinates (β := Fin d) θ zero) := by
  classical
  let V := valueSpan θ
  let _ : Module.Finite ℚ V :=
    Module.Finite.span_of_finite ℚ (Set.finite_range θ)
  let lift (i : ι) : V := ⟨θ i, Submodule.subset_span (Set.mem_range_self i)⟩
  let p : Unit → V := fun _ ↦ lift zero
  have hp : LinearIndependent ℚ p := by
    apply linearIndependent_unique_iff.mpr
    intro h
    have he := congrArg (fun x : V ↦ (x : ℝ)) h
    change θ zero = 0 at he
    rw [hzero] at he
    exact one_ne_zero he
  let β := Basis.sumExtendIndex hp
  let B : Basis (Unit ⊕ β) ℚ V := Basis.sumExtend hp
  let _ : Finite (Unit ⊕ β) := Module.Finite.finite_basis B
  let _ : Finite β := Finite.of_injective (Sum.inr : β → Unit ⊕ β) Sum.inr_injective
  let _ : Fintype β := Fintype.ofFinite β
  let e := Fintype.equivFin β
  let a (i : ι) (j : Unit ⊕ β) := B.repr (lift i) j
  let D : ℕ := ∏ v : ι × (Unit ⊕ β), (a v.1 v.2).den
  have hD : 0 < D := Finset.prod_pos fun _ _ ↦ Rat.den_pos _
  let c (i : ι) (j : Unit ⊕ β) : ℤ :=
    (a i j).num * ((D / (a i j).den : ℕ) : ℤ)
  have c_rat (i : ι) (j : Unit ⊕ β) : (c i j : ℚ) = (D : ℚ) * a i j := by
    have hd : (a i j).den ∣ D := by
      exact Finset.dvd_prod_of_mem (fun v : ι × (Unit ⊕ β) ↦ (a v.1 v.2).den)
        (s := Finset.univ) (a := (i, j)) (Finset.mem_univ _)
    have he := Nat.mul_div_cancel' hd
    have he' : ((a i j).den : ℚ) * ((D / (a i j).den : ℕ) : ℚ) = D := by exact_mod_cast he
    calc
      (c i j : ℚ) =
          ((a i j).den : ℚ) * (a i j) * ((D / (a i j).den : ℕ) : ℚ) := by
        change (((a i j).num * ((D / (a i j).den : ℕ) : ℤ) : ℤ) : ℚ) = _
        rw [Int.cast_mul, Int.cast_natCast, Rat.den_mul_eq_num]
      _ = (D : ℚ) * a i j := by rw [← he']; ring
  have c_real (i : ι) (j : Unit ⊕ β) : (c i j : ℝ) = (D : ℝ) * (a i j : ℝ) := by
    exact_mod_cast c_rat i j
  have hb0 : B (Sum.inl ()) = lift zero := by
    simp only [B, Basis.sumExtend, Basis.reindex_apply, Basis.extend_apply_self]
    rfl
  have ha0 : a zero (Sum.inl ()) = 1 := by
    simp [a, ← hb0, Basis.repr_self]
  have ham (j : β) : a zero (Sum.inr j) = 0 := by
    simp [a, ← hb0, Basis.repr_self]
  refine ⟨Fintype.card β, ?_, ⟨{
    denominator := D
    pos := hD
    basisValues := fun j ↦ (B (Sum.inr (e.symm j)) : ℝ)
    constant := fun i ↦ c i (Sum.inl ())
    coeff := fun i j ↦ c i (Sum.inr (e.symm j))
    value_eq := ?_
    constant_zero := ?_
    coeff_zero := ?_
  }⟩⟩
  · change Fintype.card β + 1 = Module.finrank ℚ V
    rw [Module.finrank_eq_card_basis B, Fintype.card_sum]
    simp [Nat.add_comm]
  · intro i
    have hv := congrArg (fun x : V ↦ (x : ℝ)) (B.sum_repr (lift i))
    simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def,
      Fintype.sum_sum_type, Fintype.sum_unique] at hv
    change (a i (Sum.inl ()) : ℝ) * (B (Sum.inl ()) : ℝ) +
      (∑ j : β, (a i (Sum.inr j) : ℝ) * (B (Sum.inr j) : ℝ)) = θ i at hv
    rw [hb0] at hv
    change (a i (Sum.inl ()) : ℝ) * θ zero + _ = θ i at hv
    rw [hzero, mul_one] at hv
    rw [← hv, mul_add, Finset.mul_sum, c_real]
    congr 1
    simp only [c_real, mul_assoc]
    symm
    exact e.symm.sum_comp (fun j : β ↦ (D : ℝ) *
      ((a i (Sum.inr j) : ℝ) * (B (Sum.inr j) : ℝ)))
  · have h := c_rat zero (Sum.inl ())
    rw [ha0, mul_one] at h
    exact_mod_cast h
  · intro j
    have h := c_rat zero (Sum.inr (e.symm j))
    rw [ham, mul_zero] at h
    exact_mod_cast h

end HigherLucas
