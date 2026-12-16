module

public import HigherLucas.Integers

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset


def diff (b : ℝ) (i : ℕ) := b⁻¹^i * (b^(2*i)-1)
def upper (b : ℝ) (k : ℕ) := ∏ i ∈ Ioc k (2*k), diff b i

variable {b : ℝ} {d i k : ℕ}

lemma diff_eq (hb : b ≠ 0) (i : ℕ) : diff b i = b^i - b⁻¹^i := by
  rw [diff, pow_mul' b 2, inv_pow]
  field_simp

lemma diff_pos (hb : 1 < b) (hi : 0 < i) : 0 < diff b i := by
  have hp := zero_lt_one.trans hb
  exact mul_pos (by positivity : 0 < b⁻¹^i) (sub_pos.mpr (one_lt_pow₀ hb (by omega)))

lemma upper_pos (hb : 1 < b) (k : ℕ) : 0 < upper b k :=
  prod_pos fun _ hi ↦ diff_pos hb (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1)

lemma Base.diff (h : Base b) (i : ℕ) :
    IntegralPair b (HigherLucas.diff b i) (HigherLucas.diff b⁻¹ i) := by
  have hi := h.exp (-(i : ℤ))
  simp only [zpow_neg, zpow_natCast, ← inv_pow] at hi
  exact h.mul hi ((h.nat (2*i)).sub paired_one)

lemma Base.upper (h : Base b) (k : ℕ) :
    IntegralPair b (HigherLucas.upper b k) (HigherLucas.upper b⁻¹ k) :=
  h.prod _ _ _ fun i _ ↦ h.diff i

lemma upper_multiple (hd : 0 < d) (hd' : d ≤ 2*k) :
    ∃ i ∈ Ioc k (2*k), d ∣ i := by
  by_cases h : k < d
  · exact ⟨d,mem_Ioc.mpr ⟨h,hd'⟩,dvd_refl d⟩
  refine ⟨d * (k / d + 1), mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩
  · exact Nat.lt_mul_div_succ k hd
  · rw [mul_add, mul_one]
    have := Nat.mul_div_le k d
    omega

lemma Base.upper_factor (h : Base b) (hd : 0 < d) (hd' : d ≤ 2*k) :
    ∃ x y : ℝ, IntegralPair b x y ∧
      HigherLucas.upper b k = (b^(2*d)-1)*x ∧
      HigherLucas.upper b⁻¹ k = (b⁻¹^(2*d)-1)*y := by
  obtain ⟨i,hi,l,hl⟩ := upper_multiple hd hd'
  let s := (Ioc k (2*k)).erase i
  let g := fun (z : ℝ) ↦ z⁻¹^i * (∑ j ∈ range l, (z^(2*d))^j) * ∏ j ∈ s, HigherLucas.diff z j
  have hg (z : ℝ) : HigherLucas.upper z k = (z^(2*d)-1)*g z := by
    rw [HigherLucas.upper, ← mul_prod_erase _ _ hi]
    unfold g
    rw [show HigherLucas.diff z i = z⁻¹^i * ((∑ j ∈ range l, (z^(2*d))^j) * (z^(2*d)-1)) by
      rw [HigherLucas.diff, geom_sum_mul, ← pow_mul, mul_assoc, ← hl]]
    ring
  have p := h.exp (-(i : ℤ))
  simp only [zpow_neg, zpow_natCast, ← inv_pow] at p
  exact ⟨g b,g b⁻¹,h.mul (h.mul p (paired_sum _ _ _ fun j _ ↦ h.pow (h.nat (2*d)) j))
    (h.prod _ _ _ fun j _ ↦ h.diff j),hg _,hg _⟩

end HigherLucas
