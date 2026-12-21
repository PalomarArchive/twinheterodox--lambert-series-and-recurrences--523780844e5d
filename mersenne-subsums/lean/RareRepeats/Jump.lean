module

public import RareRepeats.ListSize

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

open Filter

/-- Integer form of a strict power gap, with exponent 1 + 1/d. -/
def Jump (d i t : ℕ) := i^(d+1) < t^d

variable {d i j t s N : ℕ}

theorem Jump.mono (h : Jump d i t) (hi : j ≤ i) (ht : t ≤ s) : Jump d j s :=
  (Nat.pow_le_pow_left hi _).trans_lt (h.trans_le (Nat.pow_le_pow_left ht _))

theorem Jump.real (h : Jump d i t) (hd : 0 < d) :
    (i:ℝ)^((1:ℝ)+1/d) < t := by
  apply lt_of_not_ge
  intro he
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) he d
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg i),
    show ((1:ℝ)+1/d)*d = ↑(d+1) by push_cast; field_simp,Real.rpow_natCast] at hh
  exact (show (i:ℝ)^(d+1) < (t:ℝ)^d by exact_mod_cast h).not_ge hh

theorem Jump.gap (h : Jump d i t) (hi : 1 ≤ i) : i < t := by
  by_contra! h'
  exact h.not_ge ((Nat.pow_le_pow_left h' d).trans (Nat.pow_le_pow_right hi (by omega)))

namespace Trial

theorem reaches (hd : 0 < d) (hn : 1 ≤ N) (hs : 8 ≤ depth d N) :
    Jump (2*d) (2*N) (horizon d N) := by
  let z := depth d N
  have hn' : N < 2^((z+1)*d) := by
    rw [mul_comm]
    exact Nat.lt_pow_of_log_lt (by decide) (Nat.lt_mul_div_succ (Nat.log 2 N) hd)
  have hz : 8 ≤ z := hs
  have hi : 2*d+1+(z+1)*d ≤ z*(2*d) := by nlinarith
  have ht : 2^(2*d+1)*N < (2^z)^(2*d) := calc
    _ < 2^(2*d+1) * 2^((z+1)*d) := Nat.mul_lt_mul_of_pos_left hn' (by positivity)
    _ ≤ _ := by rw [←pow_add,←pow_mul]; exact Nat.pow_le_pow_right (by decide) hi
  unfold Jump horizon
  rw [mul_pow,mul_pow,pow_succ N,←mul_assoc,mul_right_comm]
  exact Nat.mul_lt_mul_of_pos_right ht (by positivity)

def Available (d N : ℕ) (L : ℕ → Prop) :=
  Jump d (2*N) (horizon (d/2) N) ∧
  ∀ e α, Amplitude N e α → ∃ i j, i < j ∧
    (Window N i ∧ L i ∧ Good N (horizon (d/2) N) e α i) ∧
    (Window N j ∧ L j ∧ Good N (horizon (d/2) N) e α j)

end Trial
end RareRepeats
