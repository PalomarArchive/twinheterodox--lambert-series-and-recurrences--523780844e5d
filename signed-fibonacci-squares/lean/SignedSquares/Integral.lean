module

public import SignedSquares.Specialize
public import LambertAlgebraic.Remove
public import QChi3.Main
public import QChi3.BAdic.All

@[expose] public section
noncomputable section
namespace SignedSquares
open Polynomial QChi3.Denom
open LambertAlgebraic (remove_origin norm_base)
variable {z : ℂ} {K i m : ℕ}

theorem Laurent.remove {A : ℤ[X]} (hA : Laurent K i m A) :
    X^(m+QChi3.contentExp K (QChi3.Mk K)) ∣ A := by
  apply remove_origin
  intro p hp
  let r := (QChi3.PK p K).coeff i
  have hi : (r.num:ℚ) = r := Rat.intCast_num_of_den_eq_one (QChi3.PK_coeff_den hp (QChi3.BAdic.badicContent hp) (integrality hp) K i)
  have hp' : (p:ℚ) ≠ 0 := by positivity
  refine ⟨r.num,?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,hi,← hA.natural hp]
  unfold r QChi3.PK
  rw [coeff_mul_C,pow_add]
  field_simp

def multiplier (K : ℕ) (z : ℂ) := aeval z (cyclotomicClearing K (QChi3.Mk K)) / z^QChi3.contentExp K (QChi3.Mk K)

/-- A single integral polynomial in the base works for each coefficient,
simultaneously at all complex points of modulus greater than one. -/
theorem coefficient (K i : ℕ) :
    ∃ A : ℤ[X], ∀ z : ℂ, 1 < ‖z‖ →
      aeval z A = multiplier K z * (Delta z K (QChi3.Mk K)).coeff i := by
  obtain ⟨m,B,hB⟩ := exists_integer_laurent_of_cyclotomic_bounds (𝕜 := ℂ) K (QChi3.Mk K) i (QChi3.Mk_le K)
    (fun d hd _ hω ↦ local_bound hω (Finset.mem_Icc.mp hd).1 K (QChi3.Mk K) i (QChi3.Mk_le K))
  have h : Laurent K i m B := hB
  obtain ⟨A,hA⟩ := h.remove
  refine ⟨A,fun z hz ↦ ?_⟩
  have he := h.specialize hz
  rw [hA,map_mul,map_pow,aeval_X,pow_add,mul_assoc] at he
  have ht := mul_left_cancel₀ (pow_ne_zero _ (norm_base hz)) he
  unfold multiplier
  have hp := norm_base hz
  rw [div_mul_eq_mul_div,ht,mul_div_cancel_left₀ _ (pow_ne_zero _ hp)]

def integralCoeff (K i : ℕ) : ℤ[X] := (coefficient K i).choose

def auxiliary (K : ℕ) (z y : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (K+1), aeval z (integralCoeff K j) * y^j

theorem auxiliary_eq (K : ℕ) (hz : 1 < ‖z‖) (y : ℂ) :
    auxiliary K z y = multiplier K z * (Delta z K (QChi3.Mk K)).eval y := by
  have hd : (Delta z K (QChi3.Mk K)).natDegree ≤ K := by
    unfold Delta
    simpa using Polynomial.natDegree_det_X_add_C_le (hankelLin z K (QChi3.Mk K)) (hankelConst z K (QChi3.Mk K))
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integralCoeff,(coefficient K i).choose_spec z hz,mul_assoc]

end SignedSquares
