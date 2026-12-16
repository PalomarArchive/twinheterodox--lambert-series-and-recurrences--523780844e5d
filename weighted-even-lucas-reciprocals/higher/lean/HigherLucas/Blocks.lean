module

public import HigherLucas.Vector
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Real

variable {b : ℝ} {j k A r : ℕ}

lemma Base.large (h : Base b) : 5/2 ≤ b := by
  obtain ⟨t,ht⟩ := h.trace
  have h₁ := h.lt
  have hb := h.pos
  have h₂ : 2 < b + b⁻¹ := by
    rw [inv_eq_one_div,←sub_lt_iff_lt_add',lt_div_iff₀ hb]
    nlinarith [sq_pos_of_pos (sub_pos.mpr h₁)]
  have ht' : 2 < t := by exact_mod_cast (ht ▸ h₂ : (2:ℝ) < ↑t)
  have h₃ : (3:ℝ) ≤ t := by exact_mod_cast ht'
  have h₄ := inv_lt_one_of_one_lt₀ h₁
  have h₅ : 2 ≤ b := by linarith
  have : b⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; gcongr
  linarith

lemma block (h : Base b) {n : ℕ} (a : ℕ → ℤ)
    (ha : ∀ i ∈ range n, a i ≤ -((i:ℤ)+1)) :
    1/4 ≤ ∏ i ∈ range n, (1-b^a i) ∧ ∏ i ∈ range n, (1-b^a i) ≤ 1 := by
  have hb := h.pos
  have hi := inv_lt_one_of_one_lt₀ h.lt
  have hq : b⁻¹ ≤ 2/5 := by
    rw [inv_eq_one_div,div_le_iff₀ hb]
    linarith [h.large]
  have hx (i : ℕ) (hi : i ∈ range n) : b^a i ≤ b⁻¹^i * b⁻¹ := by
    rw [←pow_succ,inv_pow,←zpow_natCast,←zpow_neg]
    exact zpow_le_zpow_right₀ h.lt.le (by have := ha i hi; omega)
  have est (l : ℕ) (hl : l ≤ n) :
      1 - (∑ i ∈ range l, b⁻¹^i) * b⁻¹ ≤ ∏ i ∈ range l, (1-b^a i) ∧
        0 ≤ ∏ i ∈ range l, (1-b^a i) ∧ ∏ i ∈ range l, (1-b^a i) ≤ 1 := by
    induction l with
    | zero => simp
    | succ l ih =>
      obtain ⟨hl',hp,hu⟩ := ih (by omega)
      have hv := hx l (mem_range.mpr hl)
      have hw : b^a l ≤ 1 := hv.trans ((mul_le_of_le_one_right (by positivity) hi.le).trans
        (pow_le_one₀ (by positivity) hi.le))
      rw [prod_range_succ,sum_range_succ]
      refine ⟨?_,mul_nonneg hp (sub_nonneg.mpr hw),mul_le_of_le_one_right hp
        (sub_le_self _ (by positivity)) |>.trans hu⟩
      nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ b^a l by positivity)]
  obtain ⟨hl,_,hu⟩ := est n le_rfl
  refine ⟨le_trans ?_ hl, hu⟩
  have hs : (∑ i ∈ range n, b⁻¹^i) ≤ 5/3 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hi)
    linarith [geom_sum_mul b⁻¹ n, show 0 ≤ b⁻¹^n by positivity]
  linarith [mul_le_mul hs hq (by positivity) (by norm_num)]

lemma quad_block (h : Base b) {n : ℕ} (a : ℕ → ℤ) (w : ℤ)
    (ha : ∀ i ∈ range n, -a i + w ≤ -((i:ℤ)+1))
    (ha' : ∀ i ∈ range n, a (n-1-i) + w ≤ -((i:ℤ)+1)) :
    1/16 ≤ ∏ i ∈ range n, quad (b^a i) (b^w) ∧
      ∏ i ∈ range n, quad (b^a i) (b^w) ≤ 1 := by
  have hb := h.pos.ne'
  simp only [quad, ←zpow_neg, ←zpow_add₀ hb, prod_mul_distrib]
  rw [←prod_range_reflect (fun i ↦ 1-b^(a i+w)) n]
  obtain ⟨p,p'⟩ := block h (fun i ↦ -a i+w) ha
  obtain ⟨q,q'⟩ := block h (fun i ↦ a (n-1-i)+w) ha'
  constructor
  · exact le_trans (by norm_num : (1:ℝ)/16 ≤ 1/4*(1/4))
      (mul_le_mul p q (by norm_num) (by linarith))
  · exact (mul_le_of_le_one_right (by linarith) q').trans p'

def step (b : ℝ) (k A r : ℕ) := (b⁻¹^2)^degreeShift k A r

lemma sample_bounds (h : Base b) (hr : 0 < r) (hj : 2*k*r ≤ j) (A : ℕ) :
    step b k A r ^ (j+1) / 64 ≤ |sample b k A r j| ∧
      |sample b k A r j| ≤ step b k A r ^ (j+1) * 16^A := by
  have hb := h.pos
  let w := -((2:ℤ)*(j+1))
  have hw : b^w = (b⁻¹^2)^(j+1) := by
    rw [←pow_mul,inv_pow,←zpow_natCast,←zpow_neg]
    congr 1
  have hk : k ≤ j := le_trans (by omega : k ≤ 2*k) ((Nat.le_mul_of_pos_right (2*k) hr).trans hj)
  have htop := quad_block h (n:=2*k*r) (fun i ↦ ↑(2*(i+1):ℕ)) w
    (by intro i hi; unfold w; omega)
    (by intro i hi; replace hi := mem_range.mp hi; unfold w; omega)
  simp only [zpow_natCast] at htop
  have hbottom := quad_block h (n:=k) pole w
    (by intro i hi; unfold pole w; omega)
    (by intro i hi; replace hi := mem_range.mp hi; unfold pole w; omega)
  have hmid : 1/4 ≤ 1-(b^w)^2 := by
    have hl : b^w ≤ b⁻¹ := by
      rw [←zpow_neg_one]
      exact zpow_le_zpow_right₀ h.lt.le (by unfold w; omega)
    have hq : b⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; gcongr; linarith [h.large]
    nlinarith [show 0 < b^w by positivity]
  have H (x y z t : ℝ) (hx : 0 ≤ x) (hy : 1/4 ≤ y) (hy' : y ≤ 1)
      (hz : 1/16 ≤ z ∧ z ≤ 1) (ht : 1/16 ≤ t ∧ t ≤ 1) :
      x/64 ≤ |x*y*z/t^A| ∧ |x*y*z/t^A| ≤ x*16^A := by
    have hty : 0 < t := by linarith [ht.1]
    have hy0 : 0 < y := by linarith
    have hz0 : 0 < z := by linarith [hz.1]
    rw [abs_of_nonneg (by positivity)]
    constructor
    · exact le_trans (by ring_nf; exact le_rfl : x/64 ≤ x*(1/4)*(1/16))
        ((mul_le_mul (mul_le_mul_of_nonneg_left hy hx) hz.1 (by norm_num) (by positivity)).trans
        (le_div_self (by positivity) (by positivity) (pow_le_one₀ hty.le ht.2)))
    · rw [div_eq_mul_inv,←inv_pow]
      apply mul_le_mul ((mul_le_of_le_one_right (by positivity) hz.2).trans
        (mul_le_of_le_one_right hx hy')) _ (by positivity) hx
      exact pow_le_pow_left₀ (by positivity) (by rw [inv_eq_one_div,div_le_iff₀ hty]; linarith [ht.1]) _
  rw [sample,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,ratio,top_eval,bottom_eval,
    prod_pow]
  have he : (b^w)^degreeShift k A r = step b k A r ^ (j+1) := by rw [hw,step,pow_right_comm]
  rw [←he]
  exact H _ _ _ _ (by positivity) hmid (sub_le_self _ (sq_nonneg _)) htop hbottom

end HigherLucas
