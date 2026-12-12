module

public import PrimeLambert.Dilation
public import PrimeLambert.Model

@[expose] public section
noncomputable section
namespace PrimeLambert
open Real Finset


theorem cancellation (V : Finset ℕ) (σ : ℕ → ℤ) (r : ℕ → ℕ) (h : Flip V σ r)
    (x : ℕ → ℕ) (hx : ∀ i ∈ V, x (r i) = x i) (F : ℕ → ℝ) :
    ∑ i ∈ V, (σ i : ℝ) * F (x i) = 0 := by
  obtain ⟨a,b,c⟩ := h
  have e : ∑ i ∈ V, (σ i : ℝ) * F (x i) = ∑ i ∈ V, -((σ i : ℝ) * F (x i)) := by
    refine sum_nbij' r r a a b b fun i hi => ?_
    simp [c i hi, hx i hi]
  rw [sum_neg_distrib] at e; linarith

theorem symmetry (t : Finset ℕ) (f : ℕ → ℝ) (K H : ℕ) (V : Finset ℕ) (σ w : ℕ → ℤ)
    (q : ℕ) (r : ℕ → ℕ) (hr : Flip V σ r) (hl : ResidueLaw t f K H V σ w q) :
    SymmetricLaw t f := by
  intro g
  rw [hl g, hl (fun x => g (-x)), neg_zero]
  congr 2
  apply sum_congr rfl; intro h _
  obtain ⟨a,b,c⟩ := hr
  refine sum_nbij' r r a a b b fun i hi => ?_
  simp [slot, c i hi]

theorem binary_square (K H : ℕ) :
    ∑ h ∈ range H, (bin (K+(h+1)))^2 = ((2:ℝ)^K)⁻¹^2 * ((1-(1/4:ℝ)^H)/3) := by
  have he : ∀ h, (bin (K+(h+1)))^2 = ((2:ℝ)^K)⁻¹^2 * (1/4) * (1/4)^h := by
    intro h
    rw [bin, pow_add, pow_succ _ h, mul_pow, mul_pow, ← pow_mul _ h, mul_comm h,
      pow_mul _ 2 h, one_div_pow _ K, one_div, show (1/2:ℝ)^2 = 1/4 by norm_num]
    ring
  simp_rw [he]
  rw [← mul_sum, geom_sum_eq (by norm_num : (1/4:ℝ) ≠ 1)]
  ring

theorem variance (t : Finset ℕ) (f : ℕ → ℝ) (K H : ℕ) (V : Finset ℕ) (σ w : ℕ → ℤ)
    (q : ℕ) (hv : V.card = 2^K) (hs : ∀ i ∈ V, σ i = 1 ∨ σ i = -1)
    (hl : ResidueLaw t f K H V σ w q) : moment t f 2 = mass K H w q := by
  have e : ∀ h, (∑ i ∈ V, ((slot K σ w q h i)^2 - 0^2)) =
      (2^K * (2 * π * (w q : ℝ))^2) * (bin (K+(h+1)))^2 := by
    intro h
    have he : ∑ i ∈ V, ((slot K σ w q h i)^2 - 0^2) =
        ∑ _i ∈ V, (2 * π * (w q : ℝ) * bin (K+(h+1)))^2 := by
      apply sum_congr rfl; intro i hi
      rcases hs i hi with b|b <;> simp [slot, b]
    rw [he, sum_const, nsmul_eq_mul, hv]; push_cast; ring
  rw [moment, hl (fun x => x^2)]
  simp_rw [e]
  rw [← mul_sum, binary_square, mass]
  have hz : (2:ℝ)^K ≠ 0 := by positivity
  rw [← div_div, div_eq_mul_inv _ (q:ℝ)]
  field_simp
  ring

end PrimeLambert
