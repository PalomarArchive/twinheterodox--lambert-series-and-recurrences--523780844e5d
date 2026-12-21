module

public import RareRepeats.Desert

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

def Clears (n : ℕ) (x : ℝ) := ∃ z : ℤ, (n:ℝ)*x = z

def Rational (x : ℝ) := ∃ n : ℕ, 0 < n ∧ Clears n x

def OddDen (x : ℝ) := ∃ n : ℕ, Odd n ∧ Clears n x

namespace Clears
variable {n m : ℕ} {x y : ℝ}

theorem zero : Clears 1 0 := ⟨0,by simp⟩

theorem add (hx : Clears n x) (hy : Clears m y) : Clears (n*m) (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨m*a+n*b,?_⟩
  push_cast
  rw [←ha,←hb]
  ring

theorem neg (hx : Clears n x) : Clears n (-x) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨-a,by rw [mul_neg,ha,Int.cast_neg]⟩

theorem double (hx : Clears n x) : Clears (2*n) x := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨2*a,by push_cast;rw [mul_assoc,ha]⟩

theorem dyadic (n : ℕ) : Clears (2^n) (q n) :=
  ⟨1,by rw [qi];push_cast;field_simp⟩

theorem mersenne {n : ℕ} (hn : 0 < n) : Clears (2^n-1) (w n) := by
  have hz : 1 ≤ 2^n := Nat.one_le_pow n 2 (by decide)
  have ht : (0:ℝ) < 2^n-1 := by linarith [two hn]
  refine ⟨1,?_⟩
  rw [Nat.cast_sub hz]
  unfold w
  push_cast
  field_simp

end Clears

variable {x y : ℝ}

theorem Rational.add (hx : Rational x) (hy : Rational y) : Rational (x+y) := by
  obtain ⟨n,hn,h⟩ := hx
  obtain ⟨m,hm,g⟩ := hy
  exact ⟨_,Nat.mul_pos hn hm,h.add g⟩

theorem Rational.neg (hx : Rational x) : Rational (-x) := by
  obtain ⟨n,hn,h⟩ := hx
  exact ⟨_,hn,h.neg⟩

theorem Rational.sub (hx : Rational x) (hy : Rational y) : Rational (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Rational.not_irrational (hx : Rational x) : ¬ Irrational x := by
  obtain ⟨n,hn,a,ha⟩ := hx
  intro hi
  apply hi
  refine ⟨(a:ℚ)/n,?_⟩
  push_cast
  rw [div_eq_iff (by positivity),mul_comm,ha]

theorem OddDen.rational (hx : OddDen x) : Rational x := by
  obtain ⟨n,hn,h⟩ := hx
  exact ⟨_,hn.pos,h⟩

theorem OddDen.add (hx : OddDen x) (hy : OddDen y) : OddDen (x+y) := by
  obtain ⟨n,hn,h⟩ := hx
  obtain ⟨m,hm,g⟩ := hy
  exact ⟨_,hn.mul hm,h.add g⟩

theorem OddDen.neg (hx : OddDen x) : OddDen (-x) := by
  obtain ⟨n,hn,h⟩ := hx
  exact ⟨_,hn,h.neg⟩

theorem OddDen.zero : OddDen 0 := ⟨_,odd_one,Clears.zero⟩

theorem OddDen.term {n : ℕ} (hn : 0 < n) : OddDen (w n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨_,?_,Clears.mersenne hn⟩
  refine ⟨2^m-1,?_⟩
  have hz : 0 < 2^m := by positivity
  rw [pow_succ]
  omega

theorem odd_cost (a : ℕ → Bool) (h t : ℕ) : OddDen (cost (digit a) h t) := by
  unfold cost
  apply Finset.sum_induction _ OddDen (fun _ _ => OddDen.add) OddDen.zero
  intro i hi
  unfold digit
  split
  · exact OddDen.term ((Nat.zero_le h).trans_lt (mem_Ioc.mp hi).1)
  · exact OddDen.zero

theorem odd_prefix (a : ℕ → Bool) (t : ℕ) : OddDen (partialSum a t) := by
  rw [←cost_prefix]
  exact odd_cost a 0 t

end RareRepeats
