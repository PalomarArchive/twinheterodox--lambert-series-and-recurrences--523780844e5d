module

public import HigherLucas.Trace
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset

variable {b x x' y y' : ℝ}


structure Base (b : ℝ) : Prop where
  lt : 1 < b
  trace : ∃ t : ℕ, b + b⁻¹ = t

lemma Base.pos (h : Base b) : 0 < b := zero_lt_one.trans h.lt

abbrev IntegralPair (b x x' : ℝ) := Pair b b⁻¹ x x'

lemma Base.mul (h : Base b) (p : IntegralPair b x x') (q : IntegralPair b y y') :
    IntegralPair b (x*y) (x'*y') := by
  obtain ⟨_, ht⟩ := h.trace
  exact Pair.mul ht (mul_inv_cancel₀ h.pos.ne') p q

lemma Base.exp (h : Base b) (k : ℤ) : IntegralPair b (b^k) ((b⁻¹)^k) := by
  obtain ⟨_, ht⟩ := h.trace
  exact Pair.unitPow ht (mul_inv_cancel₀ h.pos.ne') k

lemma Base.nat (h : Base b) (k : ℕ) : IntegralPair b (b^k) ((b⁻¹)^k) := by
  simpa only [zpow_natCast] using h.exp (k : ℤ)

lemma Base.pow (h : Base b) (p : IntegralPair b x x') (k : ℕ) :
    IntegralPair b (x^k) (x'^k) := by
  obtain ⟨_, ht⟩ := h.trace
  exact Pair.pow ht (mul_inv_cancel₀ h.pos.ne') p k

lemma Pair.neg (p : Pair b y x x') : Pair b y (-x) (-x') := by
  obtain ⟨a,c,h,h'⟩ := p
  exact ⟨-a,-c,by push_cast; constructor <;> linarith⟩

lemma Pair.sub (p : IntegralPair b x x') (q : IntegralPair b y y') :
    IntegralPair b (x-y) (x'-y') := by
  simpa only [sub_eq_add_neg] using p.add q.neg

lemma paired_one : IntegralPair b 1 1 := by simpa using (Pair.int (x:=b) (y:=b⁻¹) 1)
lemma paired_zero : IntegralPair b 0 0 := by simpa using (Pair.int (x:=b) (y:=b⁻¹) 0)

lemma Base.prod (h : Base b) {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (p : ∀ i ∈ s, IntegralPair b (f i) (g i)) :
    IntegralPair b (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (paired_one (b:=b))
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact h.mul (p i (by simp)) (ih fun j hj ↦ p j (mem_insert_of_mem hj))

lemma paired_sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (p : ∀ i ∈ s, IntegralPair b (f i) (g i)) :
    IntegralPair b (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (paired_zero (b:=b))
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (p i (by simp)).add (ih fun j hj ↦ p j (mem_insert_of_mem hj))

lemma Base.descend (h : Base b) (p : IntegralPair b x x) : ∃ z : ℤ, x = z :=
  p.descend (ne_of_gt ((inv_lt_one_of_one_lt₀ h.lt).trans h.lt))

end HigherLucas
