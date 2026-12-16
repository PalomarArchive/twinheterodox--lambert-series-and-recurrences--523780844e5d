module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Polynomial


def rising : ℕ → ℤ[X]
  | 0 => 1
  | k+1 => (X + C (k + 1 : ℤ)) * rising k

lemma rising_degree (k : ℕ) : (rising k).natDegree ≤ k := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    rw [rising]
    have h : (X + C (k+1 : ℤ)).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) (by simp)
    exact natDegree_mul_le.trans (by omega)

def evaluate (s : ℕ) (x : ℝ) := (rising s).eval₂ (Int.castRingHom ℝ) x

lemma evaluate_zero (x : ℝ) : evaluate 0 x = 1 := by simp [evaluate, rising]

lemma evaluate_next (s : ℕ) (x : ℝ) :
    evaluate (s+1) x = (x+(s:ℝ)+1) * evaluate s x := by
  simp [evaluate, rising, add_assoc]

theorem evaluate_pos (s n : ℕ) :
    evaluate s n = (s.factorial:ℝ) * (n+s).choose s := by
  rw [← Nat.cast_mul, ← Nat.ascFactorial_eq_factorial_mul_choose]
  induction s with
  | zero => simp [evaluate_zero]
  | succ s ih =>
    rw [evaluate_next, ih, Nat.ascFactorial_succ]
    push_cast
    ring

theorem evaluate_neg (s n : ℕ) :
    evaluate s (-((n:ℝ)+1)) = (-1:ℝ)^s * n.descFactorial s := by
  induction s with
  | zero => simp [evaluate_zero]
  | succ s ih =>
    rw [evaluate_next, ih, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    by_cases h : s ≤ n
    · rw [Nat.cast_sub h]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < s)]
      simp

def numerator (s i : ℕ) : ℤ := 2 * (rising s).coeff (2*i+1)

lemma odd_part (m s : ℕ) (x : ℝ) :
    (∑ i ∈ range (2*m+1), ((rising s).coeff i : ℝ)*x^i) -
      (∑ i ∈ range (2*m+1), ((rising s).coeff i : ℝ)*(-x)^i) =
        ∑ i ∈ range m, (numerator s i : ℝ)*x^(2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)+1 = (2*m+1+1)+1 by omega]
    simp only [sum_range_succ _ (2*m+1+1), sum_range_succ _ (2*m+1),
      sum_range_succ _ m, show (-x)^(2*m+1+1) = x^(2*m+1+1) from
        (show Even (2*m+1+1) from ⟨m+1, by omega⟩).neg_pow x,
      show (-x)^(2*m+1) = -(x^(2*m+1)) from (show Odd (2*m+1) from ⟨m,rfl⟩).neg_pow x]
    unfold numerator at *
    push_cast at *
    rw [← ih]
    ring

theorem evaluate_diff (m s : ℕ) (h : s ≤ 2*m) (x : ℝ) :
    evaluate s x - evaluate s (-x) = ∑ i ∈ range m, (numerator s i : ℝ)*x^(2*i+1) := by
  have hd := Nat.lt_succ_of_le ((rising_degree s).trans h)
  unfold evaluate
  rw [eval₂_eq_sum_range' _ hd,eval₂_eq_sum_range' _ hd]
  exact odd_part m s x

end HigherLucas
