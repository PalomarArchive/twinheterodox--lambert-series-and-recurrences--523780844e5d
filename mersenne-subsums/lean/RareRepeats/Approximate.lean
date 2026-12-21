module

public import RareRepeats.Truncate

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

open RareRepeats.Path

def Translates (y : ℝ) := ∀ x, Rational x → Liouville (x+y)

variable {f : ℕ → ℝ} {b : ℕ → Bool}

theorem close_bound {i d m : ℕ} (hi : 0 < i) (hd : 0 < d) (hb : d ≤ 2^(101*i)) :
    2*q ((101*m+2)*i) < 1/(d:ℝ)^m := by
  have ht : 101*i*m+1 < (101*m+2)*i := by nlinarith
  have he := qlt ht
  rw [qs] at he
  refine (show 2*q ((101*m+2)*i) < q (101*i*m) by linarith).trans_le ?_
  rw [qi,pow_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb) _)

theorem approximate (hf : Weight f) (hs : Summable f) (hz : b 0 = false) (he : Endless b)
    (hb : Spaced b) (hd : Desert b) : Translates (total f b) := by
  rintro x ⟨c,hc,hx⟩ m
  obtain ⟨i,hi,_,hi'⟩ := hd (101*m+2) (2*c)
  obtain ⟨j,hj,_,n,hn,hn',h⟩ := small_den hf hb i
  obtain ⟨a,ha⟩ := (hx.add h).double
  let d := 2*(c*n)
  have dp : 1 < d := by
    have := Nat.mul_pos hc hn
    unfold d
    omega
  have dv : d ≤ 2^(101*i) := by
    have he := Nat.lt_two_pow_self (n:=i)
    rw [show 101*i = i+100*i by omega,pow_add]
    unfold d
    rw [←mul_assoc]
    exact Nat.mul_le_mul (hi.trans he.le)
      (hn'.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hq : (a:ℝ)/((d:ℤ):ℝ) = x+tab f b i := by
    push_cast
    rw [div_eq_iff (by positivity),mul_comm]
    exact ha.symm
  refine ⟨a,d,by exact_mod_cast dp,?_⟩
  rw [hq,add_sub_add_left_eq_sub]
  have hu := tail_est hf hs hz he ((101*m+2)*i)
  have hg : i ≤ (101*m+2)*i := Nat.le_mul_of_pos_left _ (by omega)
  rw [tab_stable hg hi'] at hu
  rw [abs_of_pos hu.1,Int.cast_natCast]
  exact ⟨by linarith [hu.1],hu.2.trans_lt (close_bound (by omega) (by omega) dv)⟩

theorem Translates.liouville {y : ℝ} (h : Translates y) : Liouville y := by
  simpa using h 0 OddDen.zero.rational

theorem Translates.shift {x y : ℝ} (h : Translates y) (hx : Rational x) : Translates (x+y) :=
  fun z hz => by rw [←add_assoc];exact h _ (hz.add hx)

theorem must_continue {a : ℕ → Bool} (hi : Liouville (subsum a)) : Endless a := by
  unfold Endless
  by_contra! h
  obtain ⟨l,hl⟩ := h
  rw [ended (h:=l) (fun i h => by simpa using hl i h)] at hi
  exact (odd_prefix a l).rational.not_irrational hi.irrational

end RareRepeats
