module

public import HigherLucas.Dominance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Real

def Encloses (x l u : ℝ) := exp l ≤ x ∧ x ≤ exp u

namespace Encloses
variable {x y l u v w : ℝ}

lemma pos (h : Encloses x l u) : 0 < x := (exp_pos _).trans_le h.1

lemma const (hx : 0 < x) : Encloses x (log x) (log x) := by simp [Encloses,exp_log hx]

lemma mul (h : Encloses x l u) (h' : Encloses y v w) :
    Encloses (x*y) (l+v) (u+w) := by
  rw [Encloses, exp_add,exp_add]
  exact ⟨mul_le_mul h.1 h'.1 (exp_pos _).le h.pos.le,
    mul_le_mul h.2 h'.2 h'.pos.le (exp_pos _).le⟩

lemma pow (h : Encloses x l u) (n : ℕ) : Encloses (x^n) (n*l) (n*u) := by
  rw [Encloses,exp_nat_mul,exp_nat_mul]
  exact ⟨pow_le_pow_left₀ (exp_pos _).le h.1 _,pow_le_pow_left₀ h.pos.le h.2 _⟩

lemma div (h : Encloses x l u) (h' : Encloses y v w) :
    Encloses (x/y) (l-w) (u-v) := by
  rw [Encloses,exp_sub,exp_sub]
  exact ⟨div_le_div₀ h.pos.le h.1 h'.pos h'.2, div_le_div₀ (exp_pos _).le h.2 (exp_pos _) h'.1⟩

end Encloses

variable {b : ℝ}

def tri (k : ℕ) := (k:ℝ)*(k+1)/2

lemma whole_bound (h : Base b) (k : ℕ) :
    Encloses (whole b k) (tri k*log b + log (1/4)) (tri k*log b) := by
  have hx (i : ℕ) : diff b (i+1) = b^(i+1) * (1-b^(-2*((i:ℤ)+1))) := by
    rw [diff_eq h.pos.ne',neg_mul,zpow_neg,show (2:ℤ)*(i+1) = ↑(2*(i+1):ℕ) by omega,
      zpow_natCast,pow_mul',inv_pow,mul_sub,mul_one]
    have hp := h.pos
    field_simp
  have ht : (∏ i ∈ range k, b^(i+1)) = exp (tri k*log b) := by
    induction k with
    | zero => simp [tri]
    | succ k ih =>
      rw [prod_range_succ,ih,show tri (k+1)*log b = tri k*log b + ↑(k+1:ℕ)*log b by
        unfold tri; push_cast; ring, exp_add,exp_nat_mul,exp_log h.pos]
  simp only [whole,hx,prod_mul_distrib,ht]
  have H := block h (n:=k) (fun i ↦ -2*((i:ℤ)+1)) (by intro i hi; omega)
  rw [Encloses,exp_add,exp_log (by norm_num : (0:ℝ) < 1/4)]
  exact ⟨mul_le_mul_of_nonneg_left H.1 (exp_pos _).le,mul_le_of_le_one_right (exp_pos _).le H.2⟩

lemma whole_range (b : ℝ) (k : ℕ) : whole b k = ∏ i ∈ Ioc 0 k, diff b i := by
  induction k with
  | zero => simp [whole]
  | succ k ih => rw [whole_succ, ih,prod_Ioc_succ_top (by omega)]

lemma upper_eq (h : Base b) (k : ℕ) : upper b k = whole b (2*k) / whole b k := by
  rw [eq_div_iff (whole_pos h.lt _).ne',mul_comm,whole_range,whole_range,upper,
    prod_Ioc_consecutive _ (by omega) (by omega)]

def principalScale (k A : ℕ) : ℝ := A * (7/2 * (k:ℝ)^2 + 3/2*k)

lemma clearing_bound (h : Base b) (k m : ℕ) :
    Encloses (clearing b m k)
      ((k+1:ℝ)*log (diff b 1) + principalScale k (2*m+1)*log b +
        (2*m+1:ℝ)*(2*log (1/4)) + log (2*m).factorial)
      ((k+1:ℝ)*log (diff b 1) + principalScale k (2*m+1)*log b -
        (2*m+1:ℝ)*log (1/4) + log (2*m).factorial) := by
  have h₁ := whole_bound h (2*k)
  rw [clearing,normalizer,both,upper_eq h]
  convert (((Encloses.const (diff_pos h.lt (by decide : 0 < 1))).pow (k+1)).mul
    ((h₁.mul (h₁.div (whole_bound h k))).pow (2*m+1))).mul (Encloses.const
      (by positivity : 0 < ((2*m).factorial:ℝ))) using 1 <;>
    unfold principalScale tri <;> push_cast <;> ring

end HigherLucas
