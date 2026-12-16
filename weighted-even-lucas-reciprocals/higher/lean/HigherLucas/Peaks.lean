module

public import HigherLucas.CoeffSize

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Real

def peak (a : ℝ) (j : ℕ) :=
  max 0 (2*((j:ℝ)+1)-a) + max 0 (-2*((j:ℝ)+1)-a)

lemma peak_eq (a : ℝ) (j : ℕ) :
    peak a j = 2*((j:ℝ)+1)-a + max 0 (|a|-2*((j:ℝ)+1)) := by
  have hj := Nat.cast_nonneg (α:=ℝ) j
  unfold peak
  rw [abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

lemma peak_le (a : ℝ) (j : ℕ) :
    peak a j ≤ 2*((j:ℝ)+1)-a + (max 0 (|a|-2*j))^2/4 -
      (max 0 (|a|-2*(j+1:ℝ)))^2/4 := by
  rw [peak_eq]
  rcases le_total (|a|-2*(j+1:ℝ)) 0 with he|he
  · rw [max_eq_left he]
    linarith [sq_nonneg (max 0 (|a|-2*j))]
  · rw [max_eq_right he, max_eq_right (show 0 ≤ |a|-2*j by linarith)]
    linarith

theorem peaks (a : ℝ) (n : ℕ) :
    ∑ j ∈ range n, peak a j ≤ n*((n:ℝ)+1)-a*n+a^2/4 := by
  suffices ∑ j ∈ range n, peak a j ≤ n*((n:ℝ)+1)-a*n+a^2/4 -
      (max 0 (|a|-2*n))^2/4 from this.trans (sub_le_self _ (by positivity))
  induction n with
  | zero => simp [sq_abs]
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith [peak_le a n]

def exponent (k A r i : ℕ) :=
  -(axis k i : ℝ)*degreeShift k A r + max 0 (-2*(axis k i:ℝ)) +
    ∑ j ∈ range (2*k*r), peak (axis k i) j

def hurdle (k i : ℕ) := (↑(2*k-1-i:ℕ):ℝ)*(↑(2*k-1-i:ℕ)+1:ℝ)

lemma exponent_le {k A r i : ℕ} (hk : 2 ≤ k) (hr : 2*r < A) (hi : i < 2*k) :
    exponent k A r i - A*hurdle k i ≤
      (4*(r:ℝ)^2-A)*k^2 + (2*r+6:ℝ)*k + A := by
  let a : ℝ := axis k i
  have hp : (↑(2*k-1-i:ℕ):ℝ)*2 = 2*k-1-a := by
    have h : (↑(2*k-1-i:ℕ):ℤ)*2 = 2*k-1-axis k i := by unfold axis; omega
    simpa [a] using congrArg (Int.cast (R:=ℝ)) h
  have ha : a ≤ 2*k := by unfold a; exact_mod_cast (show axis k i ≤ 2*(k:ℤ) by unfold axis; omega)
  have ha' : -(2*(k:ℝ)) ≤ a := by unfold a; exact_mod_cast (show -(2*(k:ℤ)) ≤ axis k i by unfold axis; omega)
  have hc : max 0 (-2*a) ≤ 4*k := max_le (by positivity) (by linarith)
  have he : hurdle k i = (k:ℝ)^2-k*a+(a^2-1)/4 := by
    unfold hurdle
    rw [show (↑(2*k-1-i:ℕ):ℝ) = (2*k-1-a)/2 by linarith]
    ring
  have hl : (degreeShift k A r : ℝ) + 2*k*r + 1 = (k:ℝ)*A := by
    exact_mod_cast (degreeShift_exact hk hr).2
  have hd := peaks a (2*k*r)
  push_cast at hd
  have hA : (1:ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
  unfold exponent
  rw [he]
  dsimp [a] at ha hc he hd ⊢
  linarith only [hc, ha,hd, hA, mul_nonneg (sub_nonneg.mpr hA) (sq_nonneg (axis k i : ℝ)),
    congrArg (fun t : ℝ ↦ (axis k i:ℝ)*t) hl]

end HigherLucas
