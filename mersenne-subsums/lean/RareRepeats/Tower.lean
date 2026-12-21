module

public import RareRepeats.Marks

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

def Rare (b : ℕ → Bool) :=
  ∃ C : ℕ, ∀ X, count b 0 X ≤ C * (Nat.log 2 (Nat.log 2 X)+1)

namespace Path.Walk
variable {P : Plan} {x : ℝ} (w : Walk P x)

theorem power (n i) : w.h n ^ ((P.d+1)^i) ≤ w.h (n+i) ^ (P.d^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hg : w.h (n+i) ^ (P.d+1) < w.h (n+i+1) ^ P.d :=
      (w.reaches (n+i)).mono (edge_ge _) le_rfl
    rw [pow_succ (P.d+1),pow_mul]
    refine (Nat.pow_le_pow_left ih _).trans ?_
    rw [←pow_mul,mul_comm, pow_mul]
    refine (Nat.pow_le_pow_left hg.le _).trans ?_
    rw [←pow_mul,pow_succ P.d,mul_comm P.d]
    exact le_rfl

theorem bernoulli (d : ℕ) (hd : 0 < d) : 2*d^d ≤ (d+1)^d := by
  have aux (i : ℕ) : (d+i)*d^i ≤ d*(d+1)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ d,pow_succ (d+1)]
      linarith only [Nat.mul_le_mul_right (d+1) ih,Nat.zero_le (i*d^i)]
  exact le_of_mul_le_mul_left (by linarith only [aux d]) hd

theorem double (n : ℕ) : w.h n ^ 2 ≤ w.h (n+P.d) := by
  have hd := (w.ok 0).1.2.1
  have hh : 0 < w.h n := by have := w.initial n;omega
  by_contra! hn
  have h1 := Nat.pow_lt_pow_left hn (show P.d^P.d ≠ 0 by positivity)
  rw [← pow_mul] at h1
  exact h1.not_ge ((Nat.pow_le_pow_right hh (bernoulli P.d hd)).trans (w.power n P.d))

theorem tower (m : ℕ) : 2^(2^m) ≤ w.h (P.d*m) := by
  induction m with
  | zero => simp only [pow_zero,pow_one,mul_zero];exact le_trans (by decide) (w.initial 0)
  | succ i ih =>
    rw [pow_succ,pow_mul,Nat.mul_succ]
    exact (Nat.pow_le_pow_left ih 2).trans (w.double _)

theorem over (X : ℕ) : X < w.h (P.d*(Nat.log 2 (Nat.log 2 X)+1)) := by
  refine lt_of_lt_of_le ?_ (w.tower _)
  exact Nat.lt_pow_of_log_lt (by decide) (Nat.lt_pow_succ_log_self (by decide) _)

end Path.Walk
end RareRepeats
