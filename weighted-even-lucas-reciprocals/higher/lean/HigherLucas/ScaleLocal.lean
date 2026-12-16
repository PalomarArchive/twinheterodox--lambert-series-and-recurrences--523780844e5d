module

public import HigherLucas.Scaled

@[expose] public section
noncomputable section
namespace HigherLucas
open Polynomial Finset


variable {b : ℝ} {i j k : ℕ}

lemma scaled_change (h : Base b) (k i : ℕ) :
    Scaled b k (changeAt (node b k i)) (changeAt (node b⁻¹ k i)) := by
  rw [changeAt,changeAt,node,node,←zpow_neg,←zpow_neg]
  exact (scaled_C _ (h.exp _)).mul h (scaled_one.sub (scaled_X h k))

lemma scaled_top (h : Base b) (k A r i : ℕ) :
    Scaled b k ((topPoly b k A r).comp (changeAt (node b k i)))
      ((topPoly b⁻¹ k A r).comp (changeAt (node b⁻¹ k i))) := by
  have p := scaled_change h k i
  simp only [topPoly,mul_comp,pow_comp,sub_comp,X_comp,one_comp,Polynomial.prod_comp]
  refine ((p.pow h _).mul h (scaled_one.sub (p.pow h _))).mul h (scaled_prod h _ _ _ ?_)
  intro j _
  simp only [zeroPair,linear,mul_comp,sub_comp,X_comp,C_comp,one_comp]
  have po := h.exp (-((↑(2*(j+1):ℕ)):ℤ))
  simp only [zpow_neg,zpow_natCast,←inv_pow] at po
  exact (scaled_one.sub ((scaled_C _ (h.nat _)).mul h p)).mul h
    (scaled_one.sub ((scaled_C _ po).mul h p))

def localRatio (b : ℝ) (k i j : ℕ) := node b k j / (node b k j - node b k i)

lemma localRatio_eq (hb : b ≠ 0) (k i j : ℕ) :
    localRatio b k i j = 1 / (1-b^(2*((i:ℤ)-j))) := by
  rw [localRatio,node,node,←axis_sub k j i,zpow_sub₀ hb,one_sub_div (zpow_ne_zero _ hb),
    div_div_eq_mul_div,one_mul]

lemma localRatio_int (h : Base b) (hi : i < 2*k) (hj : j < 2*k) (hne : j ≠ i) :
    IntegralPair b (upper b k * localRatio b k i j) (upper b⁻¹ k * localRatio b⁻¹ k i j) := by
  rw [localRatio_eq h.pos.ne',localRatio_eq (inv_ne_zero h.pos.ne'),mul_one_div,mul_one_div]
  rcases lt_or_gt_of_ne hne with hl | hl
  · rw [show (2:ℤ)*((i:ℤ)-j) = (↑(2*(i-j):ℕ) : ℤ) by omega,zpow_natCast,zpow_natCast]
    exact h.div_upper (by omega) (by omega)
  · rw [show (2:ℤ)*((i:ℤ)-j) = -(↑(2*(j-i):ℕ) : ℤ) by omega,zpow_neg,zpow_neg,zpow_natCast,
      zpow_natCast,←inv_pow,←inv_pow,inv_inv]
    exact h.div_long (by omega) (by omega)

def analyticPart (b : ℝ) (k A r i : ℕ) :=
  (topPoly b k A r).comp (changeAt (node b k i)) *
    ∏ j ∈ (range (2*k)).erase i, geom A (localRatio b k i j)^A

lemma analyticPart_int (h : Base b) (hi : i < 2*k) (A r : ℕ) :
    Scaled b k (analyticPart b k A r i) (analyticPart b⁻¹ k A r i) := by
  refine (scaled_top h k A r i).mul h (scaled_prod h _ _ _ ?_)
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  exact (scaled_geom h (localRatio_int h hi (mem_range.mp hj) hne) A).pow h A

end HigherLucas
