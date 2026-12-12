module
-- Adapted from twinheterodox/dirichlet-series at baff58e, even-beta-independence (Apache-2.0).

public import HigherLucas.Coordinates
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset
variable {ι β : Type*} [Fintype ι] [Fintype β] {θ : ι → ℝ} {zero : ι}

def coordSize (coords : IntegerCoordinates (β := β) θ zero) :=
  ∑ i, ∑ j, |(coords.coeff i j : ℝ)|

theorem near_integer (coords : IntegerCoordinates (β := β) θ zero)
    {Q : ℕ} (hQ : 0 < Q) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ^ Fintype.card β ∧
      ∀ (H : ℝ) (L : ι → ℤ), (∀ i, |(L i : ℝ)| ≤ H) →
        ∃ W : ℤ, |(W : ℝ) - q * (coords.denominator : ℝ) * (∑ i, (L i : ℝ)*θ i)| ≤
          H * coordSize coords / Q := by
  classical
  obtain ⟨q, hq, hQd, p, hp⟩ := simultaneous_approximation coords.basisValues hQ
  let z (i : ι) : ℤ := coords.constant i * (q : ℤ) + ∑ j, coords.coeff i j * p j
  let err (i : ι) : ℝ := (z i : ℝ) - (q : ℝ) * ((coords.denominator : ℝ) * θ i)
  have err_eq (i : ι) : err i = ∑ j, (coords.coeff i j : ℝ) *
      ((p j : ℝ) - (q : ℝ) * coords.basisValues j) := by
    change (z i : ℝ) - (q : ℝ) * ((coords.denominator : ℝ) * θ i) = _
    rw [coords.value_eq i]
    simp only [z, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.mul_sum]
    have hmul : (∑ j, (q : ℝ) * ((coords.coeff i j : ℝ) * coords.basisValues j)) =
        ∑ j, (coords.coeff i j : ℝ) * ((q : ℝ) * coords.basisValues j) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hmul]
    ring
  have err_le (i : ι) : |err i| ≤ (∑ j, |(coords.coeff i j : ℝ)|) / (Q : ℝ) := by
    rw [err_eq, div_eq_mul_inv, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (by simpa [one_div] using (hp j).le) (abs_nonneg _)
  refine ⟨q,hq,hQd,?_⟩
  intro H L hL
  let W : ℤ := ∑ j, L j * z j
  have hW : (W : ℝ) =
      (q : ℝ) * (coords.denominator : ℝ) * (∑ j, (L j : ℝ) * θ j) +
        ∑ j, (L j : ℝ) * err j := by
    dsimp [W, err]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have hmul : (∑ j, (L j : ℝ) * ((q : ℝ) * ((coords.denominator : ℝ) * θ j))) =
        ∑ j, (q : ℝ) * (coords.denominator : ℝ) * ((L j : ℝ) * θ j) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hmul]
    ring
  refine ⟨W,?_⟩
  rw [hW,add_sub_cancel_left,coordSize,mul_sum,sum_div]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ ↦ ?_
  rw [abs_mul,mul_div_assoc]
  exact mul_le_mul (hL i) (err_le i) (abs_nonneg _) ((abs_nonneg _).trans (hL i))

theorem force_zero {x : ℝ} {W : ℤ} (h : |x| ≤ 1/2) (hd : |(W : ℝ)-x| < |x|) : False := by
  have hw : |(W:ℝ)| < 1 := by
    have hs := abs_add_le ((W:ℝ)-x) x
    rw [sub_add_cancel] at hs
    linarith
  have hw' : |W| < (1:ℤ) := by exact_mod_cast hw
  have he : W = 0 := by obtain ⟨_,_⟩ := abs_lt.mp hw'; omega
  simp [he] at hd

end HigherLucas
