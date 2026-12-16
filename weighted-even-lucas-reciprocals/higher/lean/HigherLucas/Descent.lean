module

public import HigherLucas.EntryClear

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset


variable {b x y : ℝ} {k m r i s : ℕ}

lemma diff_inv (hb : b ≠ 0) (k : ℕ) : diff b⁻¹ k = -1 * diff b k := by
  rw [diff_eq (inv_ne_zero hb),diff_eq hb,inv_inv]
  ring

lemma whole_invariant (hb : b ≠ 0) (k : ℕ) : whole b⁻¹ (2*k) = whole b (2*k) := by
  simp only [whole,diff_inv hb,prod_mul_distrib,prod_const,card_range,pow_mul]
  norm_num

lemma upper_parity (hb : b ≠ 0) (k : ℕ) : upper b⁻¹ k = (-1:ℝ)^k * upper b k := by
  simp only [upper,diff_inv hb,prod_mul_distrib,prod_const,Nat.card_Ioc,show 2*k-k=k by omega]

def normalizer (b : ℝ) (m k : ℕ) := diff b 1 ^ (k+1) * both b k (2*m+1)

lemma normalizer_pos (hb : 1 < b) (m k : ℕ) : 0 < normalizer b m k := by
  have := diff_pos hb (show 0 < 1 by decide)
  have := whole_pos hb (2*k)
  have := upper_pos hb k
  unfold normalizer both
  positivity

lemma normalizer_flip (hb : b ≠ 0) (m k : ℕ) :
    normalizer b⁻¹ m k = - normalizer b m k := by
  have he : ((-1:ℝ)^k) ^ (2*m+1) = (-1)^k := by
    rw [pow_succ,pow_mul,←pow_mul (-1:ℝ) k 2, mul_comm k 2, pow_mul, neg_sq,one_pow,one_pow,one_pow,one_mul]
  rw [normalizer,normalizer,both,both,diff_inv hb,whole_invariant hb,upper_parity hb,
    mul_left_comm (whole b (2*k)),mul_pow,mul_pow ((-1:ℝ)^k),he,pow_succ (-1:ℝ)]
  have hi : (-1:ℝ)^k * (-1)^k = 1 := by rw [←mul_pow];simp
  linear_combination -(diff b 1^(k+1) * (whole b (2*k)*upper b k)^(2*m+1)) * hi

lemma swapped (h : Base b) (p : IntegralPair b x y) : IntegralPair b y x := by
  obtain ⟨a,d,hx,hy⟩ := p
  obtain ⟨t,ht⟩ := h.trace
  refine ⟨a+d*t,-d,?_⟩
  push_cast
  rw [← ht,hx,hy]
  constructor <;> ring

lemma ordinary (h : Base b)
    (p : IntegralPair b (both b k (2*m+1) * x) (both b⁻¹ k (2*m+1) * y)) :
    ∃ z : ℤ, normalizer b m k * (x-y) = z := by
  have q := h.mul (h.pow (h.diff 1) (k+1)) p
  rw [←mul_assoc,←mul_assoc] at q
  change IntegralPair b (normalizer b m k*x) (normalizer b⁻¹ m k*y) at q
  rw [normalizer_flip h.pos.ne'] at q
  apply h.descend
  convert q.add (swapped h q) using 1 <;> ring

theorem ordinary_constant (h : Base b) (hi : i < k) (hs : s ≤ 2*m) (r : ℕ) :
    ∃ z : ℤ, normalizer b m k * (weight b m k r i s * correction b s i -
      other b m k r i s * correction b⁻¹ s i) = z :=
  ordinary h (constant_cleared h hi m r s hs)

theorem ordinary_weight (h : Base b) (hi : i < k) (hs : s ≤ 2*m) (r : ℕ) :
    ∃ z : ℤ, normalizer b m k * (weight b m k r i s - other b m k r i s) = z :=
  ordinary h (weight_cleared h hi m r s hs)

end HigherLucas
