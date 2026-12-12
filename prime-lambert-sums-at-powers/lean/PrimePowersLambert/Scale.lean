module

public import PrimePowersLambert.Divergent

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def scaled (Q : ℕ) (c : ℕ → ℕ → ℤ) (p k : ℕ) : ℤ := Q * c p k

theorem regular_scaled (D Q : ℕ) (J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hQ : 0 < Q) : Regular D (Q*J) (scaled Q c) := by
  refine ⟨hc.1,mul_pos (by positivity) hc.2.1,?_,?_⟩
  · intro p k
    rw [scaled,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg Q)]
    exact mul_le_mul_of_nonneg_left (hc.2.2.1 p k) (by positivity)
  intro p i j h
  rw [scaled,scaled,hc.2.2.2 p i j h]

theorem clear_tail (Q : ℕ) (c : ℕ → ℕ → ℤ) (r : ℝ) :
    tail r (scaled Q c) 0 = Q * tail r c 0 := by
  simp only [tail,digit,scaled,← mul_sum,Int.cast_mul,Int.cast_natCast,
    ← tsum_mul_left,mul_assoc]

theorem clear_rational (c : ℕ → ℕ → ℤ) (r : ℝ) (q : ℚ) (h : tail r c 0 = q) :
    whole (tail r (scaled q.den c) 0) := by
  refine ⟨q.num,?_⟩
  rw [clear_tail,h,Rat.cast_def]
  have hd := q.den_pos
  field_simp

theorem rational_cost (D b : ℕ) (r J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hr : 0 < r) (hr' : r ≤ 1/2) (hbr : (b:ℝ)*r = 1)
    (h : ∃ q : ℚ, tail r c 0 = q) : Summable (cost c) := by
  obtain ⟨q,hq⟩ := h
  have hd := q.den_pos
  have ha : cost (scaled q.den c) = cost c := by
    funext p
    have he : active (scaled q.den c) p ↔ active c p := by
      unfold active
      apply and_congr_right'
      exact exists_congr fun k => ⟨fun h h' => h (by simp [scaled,h']),
        fun h => mul_ne_zero (by exact_mod_cast hd.ne') h⟩
    unfold cost
    by_cases hp : active c p
    · exact (ite_eq_left (he.mpr hp)).trans (ite_eq_left hp).symm
    exact (ite_eq_right (mt he.mp hp)).trans (ite_eq_right hp).symm
  rw [← ha]
  exact integral_cost _ b _ _ _ (regular_scaled _ _ _ _ hc hd) hr hr' hbr
    (clear_rational c r q hq)

theorem base (b : ℕ) (hb : 2 ≤ b) :
    0 < (b:ℝ)⁻¹ ∧ (b:ℝ)⁻¹ ≤ 1/2 ∧ (b:ℝ)*(b:ℝ)⁻¹ = 1 := by
  have h : (2:ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨by positivity,?_,mul_inv_cancel₀ (by positivity)⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

end PrimePowersLambert
