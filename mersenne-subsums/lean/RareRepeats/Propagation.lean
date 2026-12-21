module

public import RareRepeats.Failure

@[expose] public section
noncomputable section
namespace RareRepeats.Trial.Early
open Finset
open scoped Classical

variable {M : ℕ}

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

end RareRepeats.Trial.Early
