module

public import HigherLucas.Shift

@[expose] public section
noncomputable section
namespace HigherLucas
open Real


def pole (i : ℕ) : ℤ := 2*i+1

def correction (b : ℝ) (s : ℕ) : ℕ → ℝ
  | 0 => 2*kernel s b - 1
  | i+1 => -correction b s i - 2*kernel s (b^pole i) + 2*kernel s (b^pole (i+1))

variable {b : ℝ} {m s : ℕ}

lemma pole_add (i : ℕ) : pole (i+1) = pole i + 2 := by unfold pole; omega
lemma pole_zero : pole 0 = 1 := by simp [pole]

lemma upper_shift (hb : 1 < b) (hs : s ≤ 2*m) (i : ℕ) :
    Shift b s (pole i) (1/2 - (-1:ℝ)^i * combination b m s + correction b s i / 2) := by
  induction i with
  | zero =>
    obtain ⟨L,R,hL,hR,h⟩ := wave_parts hb hs
    rw [Shift,pole_zero,correction,pow_zero,← h]
    refine ⟨_,_,hL, right_drop.mp hR,?_⟩
    rw [zpow_one]
    ring
  | succ i ih =>
    rw [correction,pole_add,pow_succ]
    convert ih.up using 1
    ring

lemma lower_shift (hb : 1 < b) (hs : s ≤ 2*m) (i : ℕ) :
    Shift b s (-(pole i)) (1/2 + (-1:ℝ)^i * combination b m s - correction b⁻¹ s i / 2) := by
  induction i with
  | zero =>
    obtain ⟨L,R,hL,hR,h⟩ := wave_parts hb hs
    rw [Shift,pole_zero,correction,pow_zero,← h]
    refine ⟨_,_,left_drop.mp hL,hR,?_⟩
    rw [zpow_neg_one]
    ring
  | succ i ih =>
    rw [correction,pole_add,pow_succ,neg_add,←sub_eq_add_neg,inv_zpow,inv_zpow,
      ←zpow_neg,←zpow_neg,neg_add,←sub_eq_add_neg]
    convert ih.down using 1
    ring

def shiftedTerm (b : ℝ) (s : ℕ) (a : ℤ) (j : ℕ) :=
  (-1:ℝ)^j * (kernel s (b^(a+((2:ℤ)*(j+1)))) - kernel s (b^(a-((2:ℤ)*(j+1)))) + 1)

lemma Shift.sum {a : ℤ} {v : ℝ} (h : Shift b s a v) : HasSum (shiftedTerm b s a) v := by
  obtain ⟨L,R,hl,hr,rfl⟩ := h
  convert hr.sub hl using 1
  funext j
  rw [shiftedTerm,show a+(2*(j+1:ℤ)) = a+2+2*j by omega,
    show a-(2*(j+1:ℤ)) = a-2-2*j by omega]
  simp only [rightWave,leftWave]
  ring

end HigherLucas
