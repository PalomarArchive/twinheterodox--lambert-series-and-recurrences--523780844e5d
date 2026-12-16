module

public import HigherLucas.DecayBound

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Real Polynomial

/-- Logarithmic bound on the action of multiplication on bounded coefficient sequences. -/
def Limits (p : ℝ[X]) (x : ℝ) :=
  ∀ (q : ℝ[X]) (y : ℝ), (∀ j, |q.coeff j| ≤ exp y) →
    ∀ j, |(p*q).coeff j| ≤ exp (x+y)

namespace Limits

variable {p q : ℝ[X]} {x y b : ℝ}

lemma mono (h : Limits p x) (hx : x ≤ y) : Limits p y :=
  fun r z hr j ↦ (h r z hr j).trans (exp_le_exp.mpr (by gcongr))

lemma coeff (h : Limits p x) (j : ℕ) : |p.coeff j| ≤ exp x := by
  have h' := h 1 0 (by intro i; rw [coeff_one]; split <;> simp) j
  simpa using h'

lemma one : Limits 1 0 := by intro q y h j; simpa using h j

lemma var : Limits X 0 := by
  intro q y h j
  rw [zero_add]
  cases j with
  | zero => simp [coeff_mul, (exp_pos y).le]
  | succ j => rw [coeff_X_mul]; exact h _

lemma scalar (c : ℝ) (hc : |c| ≤ exp x) : Limits (C c) x := by
  intro q y h j
  rw [coeff_C_mul,abs_mul,exp_add]
  exact mul_le_mul hc (h _) (abs_nonneg _) (exp_pos _).le

lemma unit_pow (hb : 0 < b) (a : ℤ) : Limits (C (b^a)) (a*log b) := by
  apply scalar
  rw [←log_zpow,exp_log (by positivity),abs_of_pos (by positivity)]

lemma mul (hp : Limits p x) (hq : Limits q y) : Limits (p*q) (x+y) := by
  intro r z h j
  rw [mul_assoc,add_assoc]
  exact hp _ _ (hq _ _ h) j

lemma pow (hp : Limits p x) (n : ℕ) : Limits (p^n) (n*x) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hp

lemma prod {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (x : ι → ℝ)
    (h : ∀ i ∈ s, Limits (p i) (x i)) : Limits (∏ i ∈ s, p i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha]
    exact (h _ (mem_insert_self _ _)).mul (ih fun i hi ↦ h i (mem_insert_of_mem hi))

lemma sub (hp : Limits p x) (hq : Limits q y) {z : ℝ} (hx : x ≤ z) (hy : y ≤ z) :
    Limits (p-q) (log 2+z) := by
  intro r w h j
  rw [sub_mul,coeff_sub,add_assoc,exp_add,exp_log (by norm_num : (0:ℝ)<2),two_mul]
  exact (abs_sub _ _).trans (add_le_add
    ((hp _ _ h j).trans (exp_le_exp.mpr (by gcongr)))
    ((hq _ _ h j).trans (exp_le_exp.mpr (by gcongr))))

lemma sum (s : Finset ℕ) (p : ℕ → ℝ[X]) (hs : 0 < s.card) (h : ∀ i ∈ s, Limits (p i) x) :
    Limits (∑ i ∈ s, p i) (log s.card+x) := by
  intro r y hr j
  rw [sum_mul,finsetSum_coeff,add_assoc,exp_add,exp_log (by positivity : (0:ℝ)<s.card)]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using (Finset.sum_le_sum (s:=s) fun i hi ↦ h i hi _ _ hr j)

end Limits

end HigherLucas
