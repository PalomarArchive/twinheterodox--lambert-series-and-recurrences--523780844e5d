module

public import HigherLucas.Split

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Polynomial


variable {b : ℝ} {i k : ℕ}

def shiftUnit (b : ℝ) (k i : ℕ) :=
  (-1:ℝ)^(2*k) * b⁻¹^(∑ j ∈ range (2*k), (j+1)) *
    ((-1:ℝ)^i * b^(2*(∑ j ∈ range i, (j+1))))

def cancelBase (b : ℝ) (k i : ℕ) :=
  shiftUnit b k i * gauss (b^2) i (2*k-1-i) * (1-b^(2*(2*k)))

lemma shiftUnit_cancel (hb : b ≠ 0) (k i : ℕ) :
    shiftUnit b k i * ((-1:ℝ)^i * b⁻¹^(2*(∑ j ∈ range i, (j+1)))) =
      (-1:ℝ)^(2*k) * b⁻¹^(∑ j ∈ range (2*k), (j+1)) := by
  rw [shiftUnit,mul_assoc,mul_mul_mul_comm ((-1:ℝ)^i),←mul_pow,neg_mul_neg,one_mul,one_pow,one_mul,
    ←mul_pow,mul_inv_cancel₀ hb,one_pow,mul_one]

lemma cancelBase_spec (hb : b ≠ 0) (hi : i < 2*k) :
    cancelBase b k i * divisor b k i = whole b (2*k) := by
  rw [cancelBase,divisor_split hb hi,poch_reverse hb,whole_poch]
  let F := (-1:ℝ)^i * b⁻¹^(2*(∑ j ∈ range i, (j+1)))
  calc
    _ = shiftUnit b k i * F *
      (gauss (b^2) i (2*k-1-i) * poch (b^2) i * poch (b^2) (2*k-1-i) *
        (1-b^(2*(2*k)))) := by unfold F;ring
    _ = _ := by
      rw [shiftUnit_cancel hb,gauss_clear,show i + (2*k-1-i)=2*k-1 by omega,
        show b^(2*(2*k)) = (b^2)^(2*k) by rw [pow_mul]]
      have hh := poch_succ (b^2) (2*k-1)
      rw [show 2*k-1+1=2*k by omega] at hh
      rw [←hh]

lemma whole_inv_ne (hb : 1 < b) (n : ℕ) : whole b⁻¹ n ≠ 0 := by
  have hp := (zero_lt_one.trans hb).ne'
  refine prod_ne_zero_iff.mpr fun i _ ↦ ?_
  rw [diff_eq (inv_ne_zero hp),inv_inv,← neg_sub,← diff_eq hp]
  exact neg_ne_zero.mpr (diff_pos hb (by omega)).ne'

lemma base_clear (h : Base b) (hi : i < 2*k) :
    IntegralPair b (whole b (2*k) * (divisor b k i)⁻¹)
      (whole b⁻¹ (2*k) * (divisor b⁻¹ k i)⁻¹) := by
  have hx := cancelBase_spec h.pos.ne' hi
  have hy := cancelBase_spec (inv_ne_zero h.pos.ne') hi
  have hn : divisor b⁻¹ k i ≠ 0 := by
    intro e
    rw [e,mul_zero] at hy
    exact whole_inv_ne h.lt _ hy.symm
  rw [← hx,← hy,mul_inv_cancel_right₀ (divisor_ne h.lt k i),mul_inv_cancel_right₀ hn]
  have pm : IntegralPair b (-1) (-1) := paired_one.neg
  have pi := h.exp (-(↑(∑ j ∈ range (2*k), (j+1)) : ℤ))
  simp only [zpow_neg,zpow_natCast,←inv_pow] at pi
  have ps : IntegralPair b (shiftUnit b k i) (shiftUnit b⁻¹ k i) :=
    h.mul (h.mul (h.pow pm _) pi) (h.mul (h.pow pm _) (h.nat _))
  exact h.mul (h.mul ps (h.gauss (h.nat 2) _ _)) (paired_one.sub (h.nat _))

end HigherLucas
