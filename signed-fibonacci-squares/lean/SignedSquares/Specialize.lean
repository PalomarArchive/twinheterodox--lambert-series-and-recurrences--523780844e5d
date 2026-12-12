module

public import QChi3.Denom.All
public import LambertAlgebraic.Specialize

@[expose] public section
noncomputable section
namespace SignedSquares
open Polynomial QChi3.Denom
open QZeta3.Generic (regularAt intPolynomialMap polynomial_mem_regularAt localEval localEval_apply)
open LambertAlgebraic (norm_base no_root eval_int)
variable {z : ℂ} {K i m : ℕ}

theorem localization (hz : 1 < ‖z‖) (K : ℕ) :
    LocData (regularAt z) (RatFunc.X : RatFunc ℂ) K (QChi3.Mk K) := by
  refine ⟨QZeta3.Generic.base_mem_regularAt _,
    QZeta3.Generic.inv_base_mem_regularAt _ (norm_base hz),
    fun n hn ↦ QZeta3.Generic.inv_geometric_mem_regularAt _ n (no_root hz (Finset.mem_Icc.mp hn).1),
    fun j hj ↦ trin_mem_regularAt z j ?_⟩
  intro he
  have hj' := (Finset.mem_Icc.mp hj).1
  apply no_root hz (n := 3*j) (by omega)
  rw [pow_mul'] at he
  rw [pow_mul']
  linear_combination (z^j-1) * he

def Laurent (K i m : ℕ) (A : ℤ[X]) : Prop :=
  intPolynomialMap (𝕜 := ℂ) (X^m) *
    (intPolynomialMap (cyclotomicClearing K (QChi3.Mk K)) *
      (Delta (RatFunc.X : RatFunc ℂ) K (QChi3.Mk K)).coeff i) = intPolynomialMap A

theorem Laurent.specialize {A : ℤ[X]} (hA : Laurent K i m A) (hz : 1 < ‖z‖) :
    z^m * (aeval z (cyclotomicClearing K (QChi3.Mk K)) * (Delta z K (QChi3.Mk K)).coeff i) = aeval z A := by
  let H := localization hz K
  let R := regularAt z
  let u : R := ⟨intPolynomialMap (𝕜 := ℂ) (X ^ m), polynomial_mem_regularAt _ _⟩
  let v : R := ⟨intPolynomialMap (𝕜 := ℂ) (cyclotomicClearing K (QChi3.Mk K)),
    polynomial_mem_regularAt _ _⟩
  let w : R := ⟨(Delta (RatFunc.X : RatFunc ℂ) K (QChi3.Mk K)).coeff i,H.Delta_coeff_mem i⟩
  let a : R := ⟨intPolynomialMap (𝕜 := ℂ) A, polynomial_mem_regularAt _ _⟩
  have he : u * (v * w) = a := Subtype.ext hA
  have heval := congrArg (localEval z) he
  have hw : localEval z w = (Delta z K (QChi3.Mk K)).coeff i := by
    have hh := Spec.specialize_Delta_coeff H (localEval z) i
    simpa only [localEval_apply,RatFunc.eval_X] using hh
  rw [map_mul,map_mul,hw] at heval
  simp only [u,v,a,localEval_apply,eval_int] at heval
  rw [map_pow,aeval_X] at heval
  exact heval

theorem Laurent.natural {A : ℤ[X]} (hA : Laurent K i m A) {p : ℕ} (hp : 2 ≤ p) :
    (p:ℚ)^m * ((QChi3.CK p K (QChi3.Mk K):ℚ) * (QChi3.Delta p K (QChi3.Mk K)).coeff i) =
      ((A.eval (p:ℤ):ℤ):ℚ) := by
  rw [mul_comm]
  exact denominators_clear_of_integer_laurent (𝕜 := ℂ) hp K (QChi3.Mk K) i m A hA

end SignedSquares
