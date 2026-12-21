module

public import RareRepeats.Tails

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

def cost (f : ℕ → ℝ) (m n : ℕ) := ∑ i ∈ Ioc m n, f i

theorem cost_join (f : ℕ → ℝ) {m k n : ℕ} (h : m ≤ k) (j : k ≤ n) :
    cost f m n = cost f m k + cost f k n := by
  unfold cost
  have d : Disjoint (Ioc m k) (Ioc k n) := by
    simp only [disjoint_left, mem_Ioc]
    omega
  rw [← sum_union d, Ioc_union_Ioc_eq_Ioc h j]

@[simp] theorem cost_self (f : ℕ → ℝ) (m : ℕ) : cost f m m = 0 := by simp [cost]
@[simp] theorem cost_one (f : ℕ → ℝ) (m : ℕ) : cost f m (m+1) = f (m+1) := by simp [cost]

theorem cost_congr {f f' : ℕ → ℝ} {m n : ℕ}
    (h : ∀ i, m < i → i ≤ n → f i = f' i) : cost f m n = cost f' m n :=
  sum_congr rfl fun i hi => h i (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2

theorem cost_w {m n : ℕ} (h : m ≤ n) : cost w m n = R m - R n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [cost_join w h (Nat.le_succ _),cost_one,ih]
    linarith [splitR n]

theorem cost_prefix (a : ℕ → Bool) (n : ℕ) : cost (digit a) 0 n = partialSum a n := by
  induction n with
  | zero => rw [cost_self,zeroP]
  | succ n ih =>
    rw [cost_join _ (Nat.zero_le n) (Nat.le_succ n),cost_one,ih,nextP]

def Live (h : ℕ) (r : ℝ) := 0 < r ∧ r ≤ R h

def Bad (i : ℕ) (r : ℝ) := R i < r ∧ r ≤ w i

namespace Run

variable {h : ℕ} {r : ℝ}

def rem (h : ℕ) (r : ℝ) : ℕ → ℝ
  | 0 => r
  | i+1 =>
    let x := rem h r i
    if h ≤ i ∧ w (i+1) < x then x - w (i+1) else x

def bits (h : ℕ) (r : ℝ) (i : ℕ) : Bool :=
  decide (h < i ∧ w i < rem h r (i-1))

theorem initial (h : ℕ) (r : ℝ) (i : ℕ) (hi : i ≤ h) : rem h r i = r := by
  induction i with
  | zero => rfl
  | succ i ih => simp [rem,show ¬ h ≤ i by omega,ih (by omega)]

theorem balance (h : ℕ) (r : ℝ) (t : ℕ) (ht : h ≤ t) :
    rem h r t = r - cost (digit (bits h r)) h t := by
  induction t, ht using Nat.le_induction with
  | base => simp [initial h r h le_rfl]
  | succ i hi ih =>
    rw [cost_join _ hi (Nat.le_succ _),cost_one,rem]
    simp only [digit,bits,decide_eq_true_eq,Nat.add_sub_cancel,Nat.lt_succ_iff]
    split <;> simp_all; ring

theorem extend {t : ℕ} (ht : h ≤ t) (hr : Live t (rem h r t))
    (ok : ¬ Bad (t+1) (rem h r t)) : Live (t+1) (rem h r (t+1)) := by
  rw [rem]
  unfold Live at hr ⊢
  unfold Bad at ok
  split
  · rename_i e
    exact ⟨sub_pos.mpr e.2,by linarith [hr.2,splitR t]⟩
  · rename_i e
    exact ⟨hr.1, le_of_not_gt fun gt => ok ⟨gt, le_of_not_gt fun p => e ⟨ht,p⟩⟩⟩

end Run
end RareRepeats
