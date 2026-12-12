module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace HigherLucas
open Polynomial


/-- Simultaneous evaluations at a unit and its inverse, in a common integral basis. -/
def Pair (x y z w : ℝ) : Prop :=
  ∃ a c : ℤ, z = a+c*x ∧ w = a+c*y

variable {x y z w z' w' : ℝ} {t : ℕ}

theorem Pair.int (a : ℤ) : Pair x y a a := ⟨a,0,by simp⟩

theorem Pair.add (h : Pair x y z w) (k : Pair x y z' w') :
    Pair x y (z+z') (w+w') := by
  obtain ⟨a,c,rfl,rfl⟩ := h
  obtain ⟨b,d,rfl,rfl⟩ := k
  exact ⟨a+b,c+d,by push_cast; constructor <;> ring⟩

theorem Pair.mul (hs : x+y=t) (hp : x*y=1)
    (h : Pair x y z w) (k : Pair x y z' w') : Pair x y (z*z') (w*w') := by
  obtain ⟨a,c,rfl,rfl⟩ := h
  obtain ⟨b,d,rfl,rfl⟩ := k
  refine ⟨a*b-c*d,a*d+b*c+c*d*t,?_⟩
  push_cast
  rw [← hs]
  constructor <;> linear_combination -(c:ℝ)*d*hp

theorem Pair.pow (hs : x+y=t) (hp : x*y=1) (h : Pair x y z w) (n : ℕ) :
    Pair x y (z^n) (w^n) := by
  induction n with
  | zero => simpa using (Pair.int (x:=x) (y:=y) 1)
  | succ n ih => rw [pow_succ,pow_succ]; exact Pair.mul hs hp ih h

theorem Pair.unitPow (hs : x+y=t) (hp : x*y=1) (k : ℤ) :
    Pair x y (x^k) (y^k) := by
  have hx : Pair x y x y := ⟨0,1,by simp⟩
  have hy : Pair x y y x := ⟨t,-1,by push_cast; constructor <;> linarith⟩
  cases k with
  | ofNat n => simpa using Pair.pow hs hp hx n
  | negSucc n =>
    have h₁ : x⁻¹ = y := inv_eq_of_mul_eq_one_right hp
    have h₂ : y⁻¹ = x := inv_eq_of_mul_eq_one_left hp
    simpa only [zpow_negSucc,← inv_pow,h₁,h₂] using
      (show Pair x y (x⁻¹^(n+1)) (y⁻¹^(n+1)) by rw [h₁,h₂]; exact Pair.pow hs hp hy _)

theorem Pair.eval (hs : x+y=t) (hp : x*y=1) (P : ℤ[X]) :
    Pair x y (aeval y P) (aeval x P) := by
  induction P using Polynomial.induction_on' with
  | add p q hi hj => rw [map_add,map_add]; exact hi.add hj
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul,map_pow,aeval_X,aeval_C,algebraMap_int_eq,Int.coe_castRingHom]
    exact Pair.mul hs hp (Pair.int _) (Pair.pow hs hp ⟨t,-1,by push_cast;constructor <;> linarith⟩ _)

theorem Pair.descend (h : Pair x y z z) (hne : x ≠ y) : ∃ a : ℤ, z = a := by
  obtain ⟨a,c,h,k⟩ := h
  have hc : (c:ℝ)*(x-y)=0 := by linarith
  have := (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr hne)
  exact ⟨a, by rw [h,this]; ring⟩

end HigherLucas
