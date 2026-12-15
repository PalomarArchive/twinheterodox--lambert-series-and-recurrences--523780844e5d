module
public import MersenneShifts.Carry
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

variable {c : ℕ → ℤ} {m M p y : ℕ}

theorem grow {d : ℤ} (hf : ∀ n, m ≤ n → n < m+M → |c (n+1)-2*c n| ≤ d)
    (h : 1+d ≤ |c m|) : 2^M + d ≤ |c (m+M)| := by
  induction M with
  | zero => simpa using h
  | succ M ih =>
    have hb := ih (fun n hn h' => hf n hn (by omega))
    have hs := abs_le.mp (hf (m+M) (by omega) (by omega))
    rw [pow_succ,← Nat.add_assoc]
    have := le_abs_self (c (m+M+1))
    have := neg_le_abs (c (m+M+1))
    rcases le_total 0 (c (m+M)) with he|he
    · rw [abs_of_nonneg he] at hb; omega
    · rw [abs_of_nonpos he] at hb; omega

/-- A bit at a prime multiple survives two spacings of low-amplitude
digits. Even the largest possible later coefficients cannot absorb it. -/
theorem detect (hp : 2 ≤ p) (hd : c y ≠ 0)
    (h1 : c (y+1) = 2*c y)
    (h2 : ∀ n, y+1 ≤ n → n < y+2*p-1 → |c (n+1)-2*c n| ≤ 1)
    (h3 : ∀ n, y+2*p-1 ≤ n → n < y+2*p-1+M → |c (n+1)-2*c n| ≤ 4^(p-1))
    (h4 : |c (y+2*p-1+M)| ≤ 2^M) : False := by
  have hh : 2 ≤ |c (y+1)| := by
    have := le_abs_self (c (y+1))
    have := neg_le_abs (c (y+1))
    omega
  have ha := propagate (a:=y+1) (M:=2*(p-1)) (c:=c) (fun n hn hn' => h2 n hn (by omega)) hh
  rw [pow_mul,show (2:ℤ)^2 = 4 by norm_num,show y+1+2*(p-1) = y+2*p-1 by omega,add_comm] at ha
  have hb := grow h3 ha
  have : (0:ℤ) < 4^(p-1) := by positivity
  omega

theorem one_step {u v : Word} {J L h : ℕ}
    (hj : J ≤ m) (hl : m ≤ L) (hp : 0 < m) (hy : y+1 = m*h)
    (hother : ∀ i ∈ Icc J L, i ∣ y+1 → i ≠ m →
      unitDigit (u i) ((y+1)/i-1) = unitDigit (v i) ((y+1)/i-1)) :
    carry u v J L (y+1) = 2*carry u v J L y + (unitDigit (u m) (h-1) - unitDigit (v m) (h-1)) := by
  rw [recur,column,column,← sum_sub_distrib]
  rw [sum_eq_single_of_mem m (mem_Icc.mpr ⟨hj,hl⟩)]
  · have hd := show m ∣ y+1 from ⟨h,hy⟩
    rw [bits,bits,ite_eq_left hd,ite_eq_left hd,hy,Nat.mul_div_cancel_left _ hp]
  · intro i hi hne
    unfold bits
    by_cases e : i ∣ y+1
    · rw [ite_eq_left e,ite_eq_left e,hother i hi e hne,sub_self]
    · simp [e]

theorem blank {u v : Word} {J L : ℕ}
    (h : ∀ i ∈ Icc J L, i ∣ y+1 →
      unitDigit (u i) ((y+1)/i-1) = unitDigit (v i) ((y+1)/i-1)) :
    carry u v J L (y+1) = 2*carry u v J L y := by
  have hh : column u J L (y+1) = column v J L (y+1) := by
    apply sum_congr rfl
    intro i hi
    by_cases he : i ∣ y+1
    · simp [bits,he,h i hi he]
    · simp [bits,he]
  rw [recur,hh,sub_self,add_zero]

theorem bit_range (d : ℝ) (q : ℕ) : 0 ≤ unitDigit d q ∧ unitDigit d q ≤ 4^q := by
  have h := one_le_pow₀ (show (1:ℤ) ≤ 4 by decide) (n:=q)
  unfold unitDigit
  split_ifs <;> constructor <;> linarith

theorem low_digit {u v : Word} {J L : ℕ} (hj : J ≤ y+1) (hl : y+1 ≤ L)
    (h : ∀ i ∈ Icc J L, i ∣ y+1 → i < y+1 → u i = v i) :
    carry u v J L (y+1) - 2*carry u v J L y =
      unitDigit (u (y+1)) 0 - unitDigit (v (y+1)) 0 := by
  have hh : ∀ i ∈ Icc J L, i ∣ y+1 → i ≠ y+1 →
      unitDigit (u i) ((y+1)/i-1) = unitDigit (v i) ((y+1)/i-1) := by
    intro i hi hd hne
    rw [h i hi hd (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hne)]
  rw [one_step hj hl (by omega) (show y+1=(y+1)*1 by omega) hh,add_sub_cancel_left]

end MersenneShifts.Stages.Binary
