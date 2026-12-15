module
public import MersenneShifts.Choices
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

variable {c : ℕ → ℤ} {g : ℕ → ℤ} {a b m M : ℕ}

theorem persist (hm : 0 < m) (hb : m ≤ b)
    (hc : ∀ n, m ≤ n → n ≤ b+M → |c n| ≤ 2^M)
    (hg : ∀ n, m ≤ n → n ≤ b+M → |g n| ≤ 1)
    (hstep : ∀ n, m ≤ n+1 → n+1 ≤ b+M → c (n+1)-2*c n = g (n+1))
    (hnz : g m ≠ 0) :
    ∃ e : ℤ, |e| = 1 ∧ ∀ n, m < n → n ≤ b → g n = e := by
  have hrange (n : ℕ) (hn : m ≤ n) (hn' : n ≤ b) : |c n| ≤ 1 := by
    by_contra! h
    have h1 := propagate (c:=c) (M:=M) (a:=n) (fun k hk hk' => by
      rw [hstep _ (by omega) (by omega)]; exact hg _ (by omega) (by omega)) (by omega)
    have := hc (n+M) (by omega) (by omega)
    omega
  have hne : c m ≠ 0 := by
    have h1 := hstep (m-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel hm] at h1
    have := abs_le.mp (hg m le_rfl (by omega))
    omega
  have h0 := abs_le.mp (hrange m le_rfl hb)
  have he : ∀ n, m ≤ n → n ≤ b → c n = c m := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ n hn ih =>
      intro hn'
      have := ih (by omega)
      have := abs_le.mp (hrange (n+1) (by omega) hn')
      have := hstep n (by omega) (by omega)
      have := abs_le.mp (hg (n+1) (by omega) (by omega))
      omega
  refine ⟨-c m,?_,?_⟩
  · rw [abs_neg]; rcases le_total 0 (c m) with h|h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  rintro (_|n) hn hn'
  · omega
  rw [← hstep _ hn.le (by omega),he _ hn.le hn',he n (by omega) (by omega)]
  ring

/-- A nonzero alternating contribution is incompatible with bounded
integer carries even in the presence of a constant background digit. -/
theorem periodic {e f : ℤ} (he : |e| = 1) (hf : |f| ≤ 1)
    (hs : ∀ n, a ≤ n → n < a+M+3 → c (n+1) = 4*c n + 3*f + e)
    (hc : |c (a+M+3)| ≤ 2^M) : False := by
  let w n := c n + f
  have hstep (n : ℕ) (hn : a ≤ n) (hn' : n < a+M+3) : w (n+1) = 4*w n + e := by
    unfold w; rw [hs n hn hn']; ring
  have he' := abs_le.mp he.le
  have hne : e ≠ 0 := fun h => by simp [h] at he
  have hw : w (a+1) ≠ 0 := by have := hstep a le_rfl (by omega); omega
  have hg : ∀ k ≤ M+2, 2^k ≤ |w (a+1+k)| := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [pow_zero,add_zero]
      have := le_abs_self (w (a+1))
      have := neg_le_abs (w (a+1))
      omega
    | succ k ih =>
      intro hk
      have hh := ih (by omega)
      have hp : 0 < (2:ℤ)^k := by positivity
      rw [← Nat.add_assoc,hstep _ (by omega) (by omega),pow_succ]
      have := le_abs_self (4*w (a+1+k)+e)
      have := neg_le_abs (4*w (a+1+k)+e)
      rcases le_total 0 (w (a+1+k)) with h|h
      · rw [abs_of_nonneg h] at hh; omega
      · rw [abs_of_nonpos h] at hh; omega
  have h := hg (M+2) le_rfl
  rw [show a+1+(M+2)=a+M+3 by omega,pow_add] at h
  have := abs_add_le (c (a+M+3)) f
  have hp : 0 < (2:ℤ)^M := by positivity
  unfold w at h
  omega

end MersenneShifts.Stages.Binary
