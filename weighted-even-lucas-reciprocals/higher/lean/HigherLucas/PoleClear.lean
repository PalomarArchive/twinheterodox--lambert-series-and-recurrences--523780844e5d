module

public import HigherLucas.UpperHalf
public import HigherLucas.Correction

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset


variable {b : ℝ} {d k : ℕ}

lemma Base.div_upper (h : Base b) (hd : 0 < d) (hd' : d ≤ 2*k) :
    IntegralPair b (HigherLucas.upper b k / (1-b^(2*d)))
      (HigherLucas.upper b⁻¹ k / (1-b⁻¹^(2*d))) := by
  obtain ⟨x,y,p,hx,hy⟩ := h.upper_factor hd hd'
  have u := one_lt_pow₀ h.lt (show 2*d ≠ 0 by omega)
  have v := pow_lt_one₀ (inv_pos.mpr h.pos).le (inv_lt_one_of_one_lt₀ h.lt)
    (show 2*d ≠ 0 by omega)
  rw [hx,hy,show b^(2*d)-1 = -(1-b^(2*d)) by ring,show b⁻¹^(2*d)-1 = -(1-b⁻¹^(2*d)) by ring,
    neg_mul,neg_mul,neg_div,neg_div,mul_div_cancel_left₀ _ (sub_ne_zero.mpr u.ne),
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr v.ne')]
  exact p.neg

lemma Base.div_short (h : Base b) (hd : 0 < d) (hd' : d ≤ 2*k) :
    IntegralPair b (HigherLucas.upper b k / (1-b^d)) (HigherLucas.upper b⁻¹ k / (1-b⁻¹^d)) := by
  have aux (z : ℝ) (hp : 0 < z) :
      HigherLucas.upper z k / (1-z^(2*d)) * (1+z^d) = HigherLucas.upper z k / (1-z^d) := by
    rw [pow_mul' z 2,show 1-(z^d)^2 = (1-z^d)*(1+z^d) by ring,
      ← div_div, div_mul_cancel₀ _ (by positivity)]
  rw [← aux b h.pos, ← aux b⁻¹ (inv_pos.mpr h.pos)]
  exact h.mul (h.div_upper hd hd') (paired_one.add (h.nat d))

lemma Base.div_long (h : Base b) (hd : 0 < d) (hd' : d ≤ 2*k) :
    IntegralPair b (HigherLucas.upper b k / (1-b⁻¹^(2*d)))
      (HigherLucas.upper b⁻¹ k / (1-b^(2*d))) := by
  have aux (z : ℝ) (hp : z ≠ 0) :
      HigherLucas.upper z k / (1-z⁻¹^(2*d)) = HigherLucas.upper z k / (1-z^(2*d)) * -z^(2*d) := by
    rw [inv_pow, show 1-(z^(2*d))⁻¹ = (1-z^(2*d)) / -z^(2*d) by field_simp;ring,
      div_div_eq_mul_div,div_mul_eq_mul_div]
  rw [aux b h.pos.ne']
  have p := aux b⁻¹ (inv_ne_zero h.pos.ne')
  rw [inv_inv] at p
  rw [p]
  exact h.mul (h.div_upper hd hd') (h.nat (2*d)).neg

lemma clear_kernel (h : Base b) (s i : ℕ) (hi : i < k) :
    IntegralPair b ((upper b k)^(s+1) * kernel s (b^pole i))
      ((upper b⁻¹ k)^(s+1) * kernel s (b⁻¹^pole i)) := by
  have hn : pole i = (↑(2*i+1:ℕ) : ℤ) := by unfold pole; omega
  rw [hn,zpow_natCast,zpow_natCast,kernel,kernel,mul_one_div,mul_one_div,← div_pow,← div_pow]
  exact h.pow (h.div_short (by omega) (by omega)) _

theorem clear_correction (h : Base b) (s i : ℕ) (hi : i < k) :
    IntegralPair b ((upper b k)^(s+1) * correction b s i)
      ((upper b⁻¹ k)^(s+1) * correction b⁻¹ s i) := by
  have two : IntegralPair b 2 2 := by simpa using (Pair.int (x:=b) (y:=b⁻¹) 2)
  have hh (j : ℕ) (hj : j < k) := h.mul two (clear_kernel h s j hj)
  induction i with
  | zero =>
    have p := (hh 0 hi).sub (h.pow (h.upper k) (s+1))
    simp only [pole_zero,zpow_one] at p
    rw [correction,correction,mul_sub,mul_sub,mul_one,mul_one,mul_left_comm _ 2,mul_left_comm _ 2]
    exact p
  | succ i ih =>
    have p := (((ih (by omega)).neg).sub (hh i (by omega))).add (hh (i+1) hi)
    simp only [correction, mul_add, mul_sub, mul_neg, mul_left_comm _ (2:ℝ)]
    exact p

end HigherLucas
