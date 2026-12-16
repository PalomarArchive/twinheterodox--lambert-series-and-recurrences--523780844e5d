module

public import HigherLucas.UpperHalf

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset


def poch (z : ℝ) (k : ℕ) := ∏ i ∈ range k, (1-z^(i+1))

lemma poch_succ (z : ℝ) (k : ℕ) : poch z (k+1) = poch z k * (1-z^(k+1)) :=
  prod_range_succ _ _

lemma poch_zero (z : ℝ) : poch z 0 = 1 := by simp [poch]

def gauss (z : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | _+1, 0 => 1
  | i+1, j+1 => gauss z i (j+1) + z^(i+1) * gauss z (i+1) j

theorem gauss_clear (z : ℝ) (i j : ℕ) :
    gauss z i j * poch z i * poch z j = poch z (i+j) := by
  induction i generalizing j with
  | zero => simp [gauss,poch_zero]
  | succ i hi =>
    induction j with
    | zero => simp [gauss,poch_zero]
    | succ j hj =>
      rw [gauss]
      calc
        _ = gauss z i (j+1) * poch z i * poch z (j+1) * (1-z^(i+1)) +
            z^(i+1) * (gauss z (i+1) j * poch z (i+1) * poch z j) * (1-z^(j+1)) := by
              rw [poch_succ z i, poch_succ z j]
              ring
        _ = _ := by
          rw [hi,hj,show i+1+j=i+(j+1) by omega,
            show i+1+(j+1)=i+(j+1)+1 by omega,poch_succ z (i+(j+1)),
            show z^(i+(j+1)+1) = z^(i+1)*z^(j+1) by rw [← pow_add]; congr 1; omega]
          ring

variable {b x y : ℝ}

lemma Base.gauss (h : Base b) (p : IntegralPair b x y) (i j : ℕ) :
    IntegralPair b (HigherLucas.gauss x i j) (HigherLucas.gauss y i j) := by
  induction i generalizing j with
  | zero => simpa only [HigherLucas.gauss] using (paired_one (b:=b))
  | succ i hi =>
    induction j with
    | zero => simpa only [HigherLucas.gauss] using (paired_one (b:=b))
    | succ j hj =>
      simp only [HigherLucas.gauss]
      exact (hi _).add (h.mul (h.pow p _) hj)

def whole (b : ℝ) (k : ℕ) := ∏ i ∈ range k, diff b (i+1)

lemma whole_succ (b : ℝ) (k : ℕ) : whole b (k+1) = whole b k * diff b (k+1) :=
  prod_range_succ _ _

lemma whole_pos (hb : 1 < b) (k : ℕ) : 0 < whole b k :=
  prod_pos fun i _ ↦ diff_pos hb (Nat.succ_pos i)

lemma Base.whole (h : Base b) (k : ℕ) :
    IntegralPair b (HigherLucas.whole b k) (HigherLucas.whole b⁻¹ k) :=
  h.prod _ _ _ fun i _ ↦ h.diff (i+1)

lemma whole_poch (b : ℝ) (k : ℕ) :
    whole b k = ((-1:ℝ)^k * b⁻¹^(∑ i ∈ range k, (i+1))) * poch (b^2) k := by
  induction k with
  | zero => simp [whole,poch_zero]
  | succ k hk =>
    rw [whole_succ, hk, sum_range_succ, pow_add, pow_succ, poch_succ, diff, pow_mul]
    ring

end HigherLucas
