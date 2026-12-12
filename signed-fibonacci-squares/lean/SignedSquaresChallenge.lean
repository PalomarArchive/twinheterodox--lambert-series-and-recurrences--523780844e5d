module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

def QChi3.chi (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

def QChi3.Denom.g2 {𝕜 : Type*} [Field 𝕜] (y : 𝕜) : 𝕜 := y / (1 - y)^2

noncomputable section
namespace SignedSquares
open Real IntermediateField QChi3.Denom
open scoped goldenRatio

def xi (b : ℝ) := ∑' n : ℕ, ((n:ℝ)+1) / (b^(n+1)+1+(b^(n+1))⁻¹)

def fibSeries : ℝ :=
  ∑' k : ℕ, ((1:ℝ)/(Nat.fib (6*k+2):ℝ)^2 - 1/(Nat.fib (6*k+4):ℝ)^2)

def fibStride (a : ℕ) :=
  ∑' n : ℕ, (QChi3.chi n:ℝ)/(Nat.fib (2*a*n):ℝ)^2

def U (T : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => T*U T (n+1)-U T n

def traceSeries (T : ℕ) := ∑' n : ℕ, (QChi3.chi n:ℝ)/(U T n:ℝ)^2

theorem fibonacci : fibSeries ∉ ℚ⟮√5⟯ := by sorry

theorem irrational : Irrational fibSeries := by sorry

theorem exclusion (b : ℝ) (hi : IsIntegral ℤ b) (hb : 1 < b)
    (hc : ∀ w : ℂ, IsConjRoot ℚ (b:ℂ) w → w ≠ (b:ℂ) → ‖w‖ ≤ 1) :
    xi b ∉ ℚ⟮b⟯ := by sorry

theorem strides (a : ℕ) (ha : 1 ≤ a) : fibStride a ∉ ℚ⟮√5⟯ := by sorry

theorem traces (T : ℕ) (hT : 3 ≤ T) : traceSeries T ∉ ℚ⟮√((T:ℝ)^2-4)⟯ := by sorry

theorem fib_identity : fibSeries = 5 * xi (φ^4) := by sorry

theorem trace_identity (T : ℕ) {x : ℝ} (hx : 1 < x) (ht : (T:ℝ) = x+x⁻¹) :
    traceSeries T = ((T:ℝ)^2-4) * xi (x^2) := by sorry

theorem paired {b : ℝ} (hb : 1 < b) : HasSum (fun k : ℕ ↦
    g2 (b^(3*k+1)) - g2 (b^(3*k+2))) (xi b) := by sorry

theorem signed {b : ℝ} (hb : 1 < b) :
    HasSum (fun n : ℕ ↦ (QChi3.chi n:ℝ)*g2 (b^n)) (xi b) := by sorry

end SignedSquares
