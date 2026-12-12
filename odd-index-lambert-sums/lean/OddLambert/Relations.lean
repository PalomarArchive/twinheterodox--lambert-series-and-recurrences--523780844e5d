module

public import OddLambert.Defs
public import OddLambert.Determinant
public import OddLambert.Double

@[expose] public section
noncomputable section
namespace OddLambert
open Finset LucasInd

theorem has_int (b : ℕ) (hb : 2 ≤ b) (u v : ℤ) :
    HasSum (term b u v) (XiR 1 1 (4*v) (u+v) ((b:ℝ)⁻¹)) := by
  refine (mixed_series hb (LucasB.good_inv hb) (4*v) (u+v)).congr_fun fun k => ?_
  unfold term
  push_cast
  ring

theorem has_linear (b : ℕ) (hb : 2 ≤ b) (u v : ℝ) :
    HasSum (term b u v) (u * A b + v * B b) := by
  have ha : HasSum (term b 1 0) (A b) := by
    simpa [term, A] using (has_int b hb 1 0).summable.hasSum
  have hw : HasSum (term b 0 1) (B b) := by
    simpa [term, B] using (has_int b hb 0 1).summable.hasSum
  refine ((ha.mul_left u).add (hw.mul_left v)).congr_fun fun k => ?_
  unfold term
  ring

theorem irrational_integer (b : ℕ) (hb : 2 ≤ b) (u v : ℤ) (hne : u ≠ 0 ∨ v ≠ 0) :
    Irrational ((u : ℝ) * A b + (v : ℝ) * B b) := by
  rw [← (has_linear b hb u v).tsum_eq, (has_int b hb u v).tsum_eq]
  exact mixed b hb _ _ (by omega)

theorem irrational_linear (b : ℕ) (hb : 2 ≤ b) (u v : ℚ) (hne : u ≠ 0 ∨ v ≠ 0) :
    Irrational ((u : ℝ) * A b + (v : ℝ) * B b) := by
  let D := u.den * v.den
  let U : ℤ := u.num * v.den
  let V : ℤ := v.num * u.den
  have hu : (u.den : ℝ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have hv : (v.den : ℝ) ≠ 0 := by exact_mod_cast v.den_ne_zero
  have hd : (D : ℝ) ≠ 0 := by simp [D, hu, hv]
  have hU : (U : ℝ) = D * (u : ℝ) := by
    simp only [U, D, Rat.cast_def, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp
  have hV : (V : ℝ) = D * (v : ℝ) := by
    simp only [V, D, Rat.cast_def, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp
  have hn : U ≠ 0 ∨ V ≠ 0 := by
    rcases hne with h | h
    · left
      have he : (U : ℝ) ≠ 0 := hU.symm ▸ mul_ne_zero hd (by exact_mod_cast h : (u : ℝ) ≠ 0)
      exact_mod_cast he
    · right
      have he : (V : ℝ) ≠ 0 := hV.symm ▸ mul_ne_zero hd (by exact_mod_cast h : (v : ℝ) ≠ 0)
      exact_mod_cast he
  apply Irrational.of_natCast_mul D
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← hU, ← hV]
  exact irrational_integer b hb U V hn

theorem independent (b : ℕ) (hb : 2 ≤ b) (r u v : ℚ)
    (h : (r : ℝ) + u * A b + v * B b = 0) : r = 0 ∧ u = 0 ∧ v = 0 := by
  by_cases hn : u ≠ 0 ∨ v ≠ 0
  · exfalso
    apply (irrational_linear b hb u v hn).ne_rat (-r)
    rw [Rat.cast_neg]
    linarith
  push Not at hn
  exact ⟨by simpa [hn.1, hn.2] using h, hn⟩

theorem irrational_shift (b : ℕ) (hb : 2 ≤ b) (r : ℚ) :
    Irrational (∑' k : ℕ, ((2 * (k : ℝ) + 1)^2 - (r : ℝ)) / ((b : ℝ)^(2*k+1)-1)) := by
  have he := (has_linear b hb (-(r : ℝ)) 1).tsum_eq
  simp only [term, one_mul] at he
  simp only [← sub_eq_neg_add] at he
  rw [he]
  simpa using irrational_linear b hb (-r) 1 (Or.inr one_ne_zero)

theorem square_two : Irrational (B 2) := by
  simpa using irrational_linear 2 (by decide) 0 1 (Or.inr one_ne_zero)

end OddLambert
