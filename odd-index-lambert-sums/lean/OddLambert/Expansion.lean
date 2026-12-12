module

public import LucasInd.Analytic.Functional

@[expose] public section
noncomputable section
namespace OddLambert
open Finset LucasInd

theorem quadratic {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ => (k : ℝ) * (k+1) * x^k) (2*x/(1-x)^3) := by
  rw [← hasSum_nat_add_iff' 1]
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hx).mul_left (2*x)
  simp only [sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  rw [show (2*x/(1-x)^3) = 2*x * (1/(1-x)^(2+1)) by ring]
  refine h.congr_fun fun n => ?_
  have hbin : (n+2).descFactorial 2 = 2 * (n+2).choose 2 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl
  have he : (n+1)*(n+2) = 2 * (n+2).choose 2 := by
    simpa [Nat.descFactorial_succ] using hbin
  have hc : ((n : ℝ)+1)*(n+2) = 2 * ((n+2).choose 2 : ℝ) := by exact_mod_cast he
  push_cast
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring, hc]
  ring

def cell (t : ℝ) (c h : ℤ) (n k : ℕ) : ℝ :=
  ((c : ℝ)*k*(k+1)+h) * (t^(2*k+1))^(n+1)

theorem row {t : ℝ} (ht : 0 < t) (hu : t < 1) (c h : ℤ) (n : ℕ) :
    HasSum (cell t c h n) (psi 1 1 c h t (n+1)) := by
  let x := (t^2)^(n+1)
  have hx : ‖x‖ < 1 := by
    rw [Real.norm_of_nonneg (by unfold x; positivity : 0 ≤ x)]
    exact pow_lt_one₀ (by positivity) (pow_lt_one₀ ht.le hu (by decide)) (by omega)
  have hs := (((quadratic hx).mul_left (c : ℝ)).add
    ((hasSum_geometric_of_norm_lt_one hx).mul_left (h : ℝ))).mul_left (t^(n+1))
  have heq : psi 1 1 c h t (n+1) =
      t^(n+1) * (c * (2*x/(1-x)^3) + h * (1-x)⁻¹) := by
    simp only [psi, wpar, Int.cast_one, one_mul, x]
    ring
  rw [heq]
  refine hs.congr_fun fun k => ?_
  simp only [cell, x, ← pow_mul, mul_add, mul_one]
  ring

end OddLambert
