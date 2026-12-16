module

public import HigherLucas.Resolve
public import HigherLucas.Correction
public import HigherLucas.Gaussian

@[expose] public section
noncomputable section
namespace HigherLucas
open Polynomial Finset


/-- The odd positions from −(2k−1) to 2k−1. -/
def axis (k i : ℕ) : ℤ := 2*i + 1 - 2*k
def node (b : ℝ) (k i : ℕ) := b^(axis k i)
def zeroPair (b : ℝ) (i : ℕ) := linear (b^(2*(i+1))) * linear (b⁻¹^(2*(i+1)))
def degreeShift (k A r : ℕ) := k*A - 2*k*r - 1
def topPoly (b : ℝ) (k A r : ℕ) :=
  X^(degreeShift k A r) * (1-X^2) * ∏ i ∈ range (2*k*r), zeroPair b i
def bottomPoly (b : ℝ) (k A : ℕ) := poles (range (2*k)) (node b k) A
def entry (b : ℝ) (k A r : ℕ) :=
  residue (range (2*k)) (node b k) A (topPoly b k A r)
def ratio (b : ℝ) (k A r : ℕ) (z : ℝ) :=
  (topPoly b k A r).eval z / (bottomPoly b k A).eval z

variable {b : ℝ} {k A r i : ℕ}

lemma axis_right (k i : ℕ) : axis k (k+i) = pole i := by unfold axis pole; omega
lemma axis_left (hi : i < k) : axis k (k-1-i) = -(pole i) := by unfold axis pole; omega
lemma axis_reflect (hi : i < 2*k) : axis k (2*k-1-i) = -axis k i := by unfold axis; omega
lemma axis_sub (k i j : ℕ) : axis k j - axis k i = 2*((j:ℤ)-i) := by unfold axis; omega
lemma node_nonzero (hb : 1 < b) (k i : ℕ) : node b k i ≠ 0 :=
  zpow_ne_zero _ (zero_lt_one.trans hb).ne'

lemma distinct (hb : 1 < b) (k : ℕ) : Function.Injective (node b k) := by
  intro i j h
  have hh := (zpow_right_strictMono₀ hb).injective h
  unfold axis at hh
  omega

lemma node_avoid (hb : 1 < b) (k i : ℕ) (j : ℤ) :
    1 - node b k i * b^(2*j) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  rw [node,←zpow_add₀ (zero_lt_one.trans hb).ne',←zpow_zero b] at he
  have h := (zpow_right_strictMono₀ hb).injective he
  unfold axis at h
  omega

lemma degreeShift_exact (hk : 2 ≤ k) (hr : 2*r < A) :
    0 < degreeShift k A r ∧ degreeShift k A r + 2*k*r + 1 = k*A := by
  unfold degreeShift
  have : k*(2*r+1) ≤ k*A := Nat.mul_le_mul_left k hr
  rw [mul_add,mul_one,←mul_assoc,mul_comm k 2] at this
  omega

lemma top_degree (hb : 1 < b) (hk : 2 ≤ k) (hr : 2*r < A) :
    (topPoly b k A r).natDegree < (range (2*k)).card*A := by
  have hp := (zero_lt_one.trans hb).ne'
  have hd : (∏ i ∈ range (2*k*r), zeroPair b i).natDegree ≤ 2*k*r * 2 := by
    apply natDegree_prod_le _ _ |>.trans
    have hh (i : ℕ) : (zeroPair b i).natDegree ≤ 2 := by
      rw [zeroPair]
      apply natDegree_mul_le.trans
      rw [linear_degree (pow_ne_zero _ hp),linear_degree (pow_ne_zero _ (inv_ne_zero hp))]
    exact (Finset.sum_le_sum (fun i _ ↦ hh i)).trans (by simp)
  have h₂ : ((1 : ℝ[X])-X^2).natDegree ≤ 2 := natDegree_sub_le _ _ |>.trans (by simp)
  rw [topPoly, card_range, mul_assoc 2 k A]
  apply lt_of_le_of_lt natDegree_mul_le
  apply lt_of_le_of_lt (Nat.add_le_add natDegree_mul_le hd)
  rw [natDegree_X_pow]
  have := degreeShift_exact hk hr
  omega

theorem resolve_grid (hb : 1 < b) (hk : 2 ≤ k) (hr : 2*r < A) (j : ℤ) :
    ratio b k A r (b^(2*j)) =
      ∑ i ∈ range (2*k), ∑ s ∈ range A,
        entry b k A r i s * kernel s (b^(axis k i + 2*j)) := by
  unfold ratio bottomPoly
  rw [resolve (by omega) (fun i _ ↦ node_nonzero hb k i) (distinct hb k).injOn
    _ (top_degree hb hk hr) (fun i _ ↦ node_avoid hb k i j)]
  simp only [entry,node,zpow_add₀ (zero_lt_one.trans hb).ne']

end HigherLucas
