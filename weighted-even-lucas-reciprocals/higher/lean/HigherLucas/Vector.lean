module

public import HigherLucas.Descent

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset


variable {b : ℝ} {m k r i s : ℕ}

def component (b : ℝ) (m k r i s j : ℕ) : ℝ :=
  if j=0 then weight b m k r i s * correction b s i - other b m k r i s * correction b⁻¹ s i
  else -2 * (-1:ℝ)^i * (weight b m k r i s - other b m k r i s) *
    (numerator s (j-1) : ℝ) / s.factorial

def clearing (b : ℝ) (m k : ℕ) := normalizer b m k * (2*m).factorial

def vector (b : ℝ) (m k r j : ℕ) :=
  clearing b m k * ∑ i ∈ range k, ∑ s ∈ range (2*m+1), component b m k r i s j

lemma component_int (h : Base b) (hi : i < k) (hs : s ≤ 2*m) (r j : ℕ) :
    ∃ z : ℤ, clearing b m k * component b m k r i s j = z := by
  rw [component,clearing]
  split
  · obtain ⟨z,hz⟩ := ordinary_constant h hi hs r
    refine ⟨z * (2*m).factorial, ?_⟩
    push_cast
    rw [←hz]
    ring
  · obtain ⟨z,hz⟩ := ordinary_weight h hi hs r
    obtain ⟨d,hd⟩ := Nat.factorial_dvd_factorial hs
    refine ⟨z*d*(-2)*(-1)^i*numerator s (j-1),?_⟩
    rw [hd]
    push_cast
    rw [←hz]
    have : (s.factorial:ℝ) ≠ 0 := by positivity
    field_simp

lemma int_sum (u : Finset ℕ) (f : ℕ → ℝ) (h : ∀ i ∈ u, ∃ z : ℤ, f i = z) :
    ∃ z : ℤ, ∑ i ∈ u, f i = z := by
  induction u using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i u hi ih =>
    obtain ⟨x,hx⟩ := h i (by simp)
    obtain ⟨y,hy⟩ := ih (fun j hj ↦ h j (mem_insert_of_mem hj))
    exact ⟨x+y,by rw [sum_insert hi,hx,hy,Int.cast_add]⟩

theorem vector_integer (h : Base b) (m k r j : ℕ) :
    ∃ z : ℤ, vector b m k r j = z := by
  simp only [vector,mul_sum]
  exact int_sum _ _ fun _ hi ↦ int_sum _ _ fun _ hs ↦
    component_int h (mem_range.mp hi) (Nat.le_of_lt_succ (mem_range.mp hs)) r j

lemma component_sum (b : ℝ) (m k r i s : ℕ) :
    ∑ j : Fin (m+1), component b m k r i s j * first (value b) m j = atom b m k r i s := by
  rw [Fin.sum_univ_succ]
  simp only [first,Fin.val_zero,Fin.val_succ,component,ite_true,Nat.succ_ne_zero,ite_false,
    Nat.add_sub_cancel,show value b 0 = 1 by simp [value],mul_one]
  rw [atom,combination,← Fin.sum_univ_eq_sum_range]
  simp_rw [div_mul_eq_mul_div,mul_assoc]
  rw [←Finset.sum_div,←mul_sum,←mul_sum,←mul_sum]
  ring

theorem vector_sum (b : ℝ) (m k r : ℕ) :
    ∑ j : Fin (m+1), vector b m k r j * first (value b) m j =
      clearing b m k * ∑ i ∈ range k, ∑ s ∈ range (2*m+1), atom b m k r i s := by
  simp only [vector,mul_assoc,←mul_sum,sum_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun s _ ↦ component_sum b m k r i s

end HigherLucas
