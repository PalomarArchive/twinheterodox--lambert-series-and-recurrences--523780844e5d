module

public import RareRepeats.Row

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
variable {n i j N : ℕ}

def base (n i : ℕ) := 2^n + i*width n

def select (p : ℕ → Prop) (n i : ℕ) :=
  if h : ∃ k, base n i < k ∧ k ≤ base n i + width n/2 ∧ p k then
    Classical.choose h
  else base n i

theorem select_range (p : ℕ → Prop) (n i : ℕ) :
    base n i ≤ select p n i ∧ select p n i ≤ base n i + width n/2 := by
  unfold select
  split
  · rename_i h
    exact ⟨(Classical.choose_spec h).1.le,(Classical.choose_spec h).2.1⟩
  omega

theorem select_ok {p : ℕ → Prop} (h : Filled p n) (hi : base n i ≤ 3*2^n) :
    p (select p n i) := by
  have ht := h _ (show 2^n ≤ base n i from Nat.le_add_right ..) hi
  unfold select
  rw [dite_eq_left ht]
  exact (Classical.choose_spec ht).2.2

def offset (N n : ℕ) := (123*N/100-2^n)/width n + 1

structure Level (N n : ℕ) : Prop extends Row n where
  lo : 2^n ≤ N
  hi : N < 2^(n+1)

theorem Level.place (h : Level N n) (hi : i < n) :
    123*N ≤ 100*base n (offset N n+i) ∧
    100*(base n (offset N n+i)+width n/2) ≤ 126*N ∧
    base n (offset N n+i) ≤ 3*2^n ∧ offset N n+i < 4000*n := by
  have hl := h.lo
  have hu := h.hi
  rw [pow_succ] at hu
  have hw := h.long
  have hv := h.upper
  have ht := Nat.div_mul_le_self (123*N/100-2^n) (width n)
  have he := Nat.lt_mul_div_succ (123*N/100-2^n) (show 0 < width n by omega)
  rw [mul_comm (width n),add_mul,one_mul] at he
  have hb : (i+1)*width n ≤ n*width n := Nat.mul_le_mul_right _ hi
  have hs : width n ≤ n*width n := Nat.le_mul_of_pos_left _ h.high
  have hh : 1000*(n*width n) ≤ N := by rw [← mul_assoc]; exact hv.trans hl
  have eq : base n (offset N n+i) = 2^n+
      ((123*N/100-2^n)/width n*width n + (i+1)*width n) := by
    unfold base offset
    ring
  have h1 : 123*N ≤ 100*base n (offset N n+i) := by
    rw [eq]
    have hh' : width n ≤ (i+1)*width n := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2 : 100*(base n (offset N n+i)+width n/2) ≤ 126*N := by rw [eq];omega
  have h3 : base n (offset N n+i) < 3*2^n := by omega
  refine ⟨h1,h2,h3.le,?_⟩
  suffices heq : (offset N n+i)*width n < 4000*n*width n from Nat.lt_of_mul_lt_mul_right heq
  unfold base at h3
  linarith [h.lower]

end Trial
end RareRepeats
