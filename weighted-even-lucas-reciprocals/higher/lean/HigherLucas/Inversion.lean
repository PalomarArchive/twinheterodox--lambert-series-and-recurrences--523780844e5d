module

public import HigherLucas.Trace
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Polynomial


/-- The residue sum at a half-power variable. -/
def poleSum (x : ℝ) (n : ℕ) (d : ℕ → ℝ) :=
  ∑ k ∈ range (n+1), (-1:ℝ)^k * x^((1:ℤ)-2*k) * d k

/-- Jouhet–Mosaki (3.12), also valid after taking a fixed linear
combination in the pole order. -/
def Residues (x : ℝ) (n e : ℕ) (d d' : ℕ → ℝ) :=
  ∀ k ≤ n, d' (n-k) = -(x^((2:ℤ)*e-2*n+2))*d k

theorem invert_sum (x : ℝ) (hx : x ≠ 0) (n e : ℕ) (hn : Odd n)
    (d d' : ℕ → ℝ) (hd : Residues x n e d d') :
    poleSum x⁻¹ n d' = x^((2:ℤ)*e) * poleSum x n d := by
  unfold poleSum
  rw [← sum_range_reflect, mul_sum]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hs : (-1:ℝ)^(n-k) = -(-1:ℝ)^k := by
    have he : (-1:ℝ)^(n-k)*(-1:ℝ)^k = -1 := by
      rw [← pow_add,Nat.sub_add_cancel h,hn.neg_one_pow]
    have hu : (-1:ℝ)^k * (-1:ℝ)^k = 1 := by rw [← mul_pow]; simp
    linear_combination (-1:ℝ)^k*he - (-1:ℝ)^(n-k)*hu
  simp only [Nat.add_sub_cancel,hs,hd k h,inv_zpow,← zpow_neg,Int.natCast_sub h]
  have ha : x^(-((1:ℤ)-2*((n:ℤ)-k))) * x^((2:ℤ)*e-2*n+2) =
      x^((2:ℤ)*e) * x^((1:ℤ)-2*k) := by
    rw [← zpow_add₀ hx,← zpow_add₀ hx];congr 1;ring
  linear_combination (-1:ℝ)^k * d k * ha

/-- The two tails are zero for positive weights. In the constant
coefficient they encode the two evaluations of P₀. -/
def Presented (x : ℝ) (n e : ℕ) (p p' : ℝ) :=
  ∃ d d' u v, Residues x n e d d' ∧
    p = u + (x^((2:ℤ)*e))⁻¹*v + poleSum x n d ∧
    p' = v + x^((2:ℤ)*e)*u + poleSum x⁻¹ n d'

theorem inversion (x : ℝ) (hx : x ≠ 0) (n e : ℕ) (hn : Odd n)
    (p p' : ℝ) (h : Presented x n e p p') :
    x^e*p = (x⁻¹)^e*p' := by
  obtain ⟨d,d',u,v,hd,rfl,rfl⟩ := h
  rw [invert_sum x hx n e hn d d' hd, mul_comm (2:ℤ), zpow_mul, zpow_natCast,
    zpow_ofNat, inv_pow]
  field_simp
  ring

end HigherLucas
