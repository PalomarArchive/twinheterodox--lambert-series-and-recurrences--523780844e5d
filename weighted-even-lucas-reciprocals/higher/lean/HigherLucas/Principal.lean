module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Polynomial

variable {c d : ℝ} {s : Finset ℕ} {v : ℕ → ℝ} {A : ℕ}

def linear (c : ℝ) := (1 : ℝ[X])-C c*X
def changeAt (c : ℝ) := C c⁻¹ * ((1 : ℝ[X])-X)
def geom (A : ℕ) (w : ℝ) := ∑ i ∈ range A, (C w*X)^i
def seriesAt (A : ℕ) (c d : ℝ) :=
  C ((1-d/c)⁻¹) * geom A (d/(d-c))

lemma linear_ne (c : ℝ) : linear c ≠ 0 := by
  intro h
  have he := congrArg (Polynomial.eval 0) h
  simp [linear] at he

lemma linear_degree (hc : c ≠ 0) : (linear c).natDegree = 1 := by
  have h : linear c = C (-c)*(X-C c⁻¹) := by
    rw [linear,mul_sub,← map_mul,neg_mul,mul_inv_cancel₀ hc,map_neg,map_neg,map_one]
    ring
  rw [h,natDegree_C_mul (neg_ne_zero.mpr hc),natDegree_X_sub_C]

lemma linear_coprime (h : c ≠ d) : IsCoprime (linear c) (linear d) := by
  refine ⟨C (d/(d-c)),C (-c/(d-c)),?_⟩
  have hd := sub_ne_zero.mpr h.symm
  rw [linear,linear,mul_sub,mul_sub,mul_one,mul_one,←mul_assoc,←mul_assoc,
    ← map_mul,←map_mul,sub_add_sub_comm,←map_add,←add_mul,← map_add,
    show d/(d-c) + -c/(d-c) = 1 by field_simp; ring,
    show d/(d-c)*c + -c/(d-c)*d = 0 by field_simp;ring,map_one,map_zero,zero_mul,sub_zero]

lemma change_linear (hc : c ≠ 0) : (changeAt c).comp (linear c) = X := by
  rw [changeAt,mul_comp,C_comp,sub_comp,one_comp,X_comp,linear,sub_sub_cancel,←mul_assoc,
    ←map_mul,inv_mul_cancel₀ hc,map_one,one_mul]

lemma linear_change (hc : c ≠ 0) (h : c ≠ d) :
    (linear d).comp (changeAt c) = C (1-d/c) * linear (d/(d-c)) := by
  have hd := sub_ne_zero.mpr h.symm
  rw [linear,sub_comp,one_comp,mul_comp,C_comp,X_comp,changeAt,
    ←mul_assoc,←map_mul,mul_sub,mul_one,linear,mul_sub,mul_one,←mul_assoc,←map_mul,
    show (1-d/c)*(d/(d-c)) = -(d*c⁻¹) by field_simp;ring,
    map_neg,neg_mul,sub_neg_eq_add, map_sub,map_one,div_eq_mul_inv]
  ring

lemma principal_inverse (A : ℕ) (hc : c ≠ 0) (h : c ≠ d) :
    X^A ∣ 1 - seriesAt A c d * (linear d).comp (changeAt c) := by
  have hp : 1 - d/c ≠ 0 := sub_ne_zero.mpr fun e ↦ h ((div_eq_one_iff_eq hc).mp e.symm).symm
  rw [seriesAt,linear_change hc h,mul_mul_mul_comm,←map_mul,inv_mul_cancel₀ hp,map_one,one_mul]
  let v := C (d/(d-c)) * X
  have he : 1 - geom A (d/(d-c)) * linear (d/(d-c)) = v^A := by
    unfold linear geom
    linear_combination geom_sum_mul v A
  rw [he]
  exact pow_dvd_pow_of_dvd (dvd_mul_left _ _) _

end HigherLucas
