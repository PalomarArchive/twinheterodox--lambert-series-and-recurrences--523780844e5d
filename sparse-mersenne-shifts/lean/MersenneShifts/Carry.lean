module
public import MersenneShifts.Binary
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

def column (u : Word) (J L m : ℕ) := ∑ i ∈ Icc J L, bits (u i) i m

def mass (u : Word) (J L : ℕ) := ∑ i ∈ Icc J L, value i (u i)

def remSum (u : Word) (J L y : ℕ) := ∑ i ∈ Icc J L, remainder (u i) i y

def load (u : Word) (J L : ℕ) : ℕ → ℤ
  | 0 => 0
  | y+1 => 2 * load u J L y + column u J L (y+1)

def carry (u v : Word) (J L y : ℕ) := load u J L y - load v J L y

variable {u v : Word} {J L y P M : ℕ}

theorem recur (u v : Word) (J L y : ℕ) :
    carry u v J L (y+1) = 2 * carry u v J L y +
      (column u J L (y+1) - column v J L (y+1)) := by
  rw [carry,load,load,carry]
  ring

theorem rescale (hJ : 3 ≤ J) (hu : ∀ i ∈ Icc J L, valid (u i)) (y : ℕ) :
    (2:ℝ)^y * mass u J L = (load u J L y:ℝ) + remSum u J L y := by
  induction y with
  | zero => simp [load,remSum,mass,initial]
  | succ y ih =>
    have hh : 2 * remSum u J L y = (column u J L (y+1):ℝ) + remSum u J L (y+1) := by
      rw [remSum,mul_sum,column,Int.cast_sum,remSum,← sum_add_distrib]
      exact sum_congr rfl (fun i hi => step (hJ.trans (mem_Icc.mp hi).1) (hu i hi))
    rw [pow_succ',mul_assoc,ih,load]
    push_cast
    linarith

theorem rem_bound (hJ : 3 ≤ J) (hu : ∀ i ∈ Icc J L, valid (u i)) (hy : y ≤ P*J) :
    |remSum u J L y| ≤ ((L:ℝ)+1)*4^P := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  have hb : ∀ i ∈ Icc J L, |remainder (u i) i y| ≤ (4:ℝ)^P := by
    intro i hi
    have h := (mem_Icc.mp hi).1
    apply small (by omega) (hu _ hi)
    exact Nat.div_le_of_le_mul (by simpa only [mul_comm] using hy.trans (Nat.mul_le_mul_left P h))
  apply (sum_le_card_nsmul _ _ _ hb).trans
  rw [nsmul_eq_mul, Nat.card_Icc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (L+1) J) (by positivity)

theorem carry_bound (hJ : 3 ≤ J) (hu : ∀ i ∈ Icc J L, valid (u i))
    (hv : ∀ i ∈ Icc J L, valid (v i)) (hy : y ≤ P*J)
    (he : |(2:ℝ)^y*(mass u J L - mass v J L)| ≤ 4) :
    |carry u v J L y| ≤ (4:ℤ) + 2*(L+1)*4^P := by
  rw [mul_sub,rescale hJ hu,rescale hJ hv] at he
  have hu' := abs_le.mp (rem_bound hJ hu hy)
  have hv' := abs_le.mp (rem_bound hJ hv hy)
  have he' := abs_le.mp he
  have hs : |(load u J L y:ℝ) - (load v J L y:ℝ)| ≤ 4 + 2*((L:ℝ)+1)*4^P := by
    rw [abs_le]; constructor <;> linarith
  unfold carry
  exact_mod_cast hs

theorem propagate {c : ℕ → ℤ} {a : ℕ} (hf : ∀ n, a ≤ n → n < a+M →
    |c (n+1)-2*c n| ≤ 1) (h : 2 ≤ |c a|) : 2^M + 1 ≤ |c (a+M)| := by
  induction M with
  | zero => simpa using h
  | succ M ih =>
    have hb := ih (fun n hn h' => hf n hn (by omega))
    have hs := abs_le.mp (hf (a+M) (by omega) (by omega))
    rw [pow_succ,← Nat.add_assoc]
    have := le_abs_self (c (a+M+1))
    have := neg_le_abs (c (a+M+1))
    rcases le_total 0 (c (a+M)) with he|he
    · rw [abs_of_nonneg he] at hb; omega
    · rw [abs_of_nonpos he] at hb; omega

/-- Within a stretch of signed binary digits a single matching digit eliminates
every earlier nonzero carry, provided there is a long enough suffix. -/
theorem reset {c : ℕ → ℤ} {a b : ℕ} (h : a ≤ b)
    (hf : ∀ n, a ≤ n → n ≤ b+M → |c (n+1)-2*c n| ≤ 1)
    (hz : c (b+1) = 2*c b) (hu : |c (b+1+M)| ≤ 2^M) : c a = 0 := by
  by_contra hne
  have hp : ∀ n, a ≤ n → n ≤ b → c n ≠ 0 := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => exact fun _ => hne
    | succ n hn ih =>
      intro hnb
      have := ih (by omega)
      have := abs_le.mp (hf n hn (by omega))
      omega
  have hb := hp b h le_rfl
  have hc : 2 ≤ |c (b+1)| := by
    have := le_abs_self (c (b+1))
    have := neg_le_abs (c (b+1))
    omega
  have := propagate (c:=c) (M:=M) (a:=b+1) (fun n hn hn' => hf _ (by omega) (by omega)) hc
  omega

end MersenneShifts.Stages.Binary
