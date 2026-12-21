module

public import RareRepeats.Choice

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
open Mesh Filter

def width (n : ℕ) := 2^n/(1000*n)

structure Row (n : ℕ) : Prop where
  high : 1 ≤ n
  lower : 2^n ≤ 2000*n*width n
  upper : 1000*n*width n ≤ 2^n
  big : 1000*2^n ≤ (width n)^2
  long : 1000 ≤ width n

theorem rows : ∀ᶠ n in atTop, Row n := by
  filter_upwards [eventually_ge_atTop 1, growth 4000000000 2] with n hn hg
  have he : 4000000000*n^2 < 2^n := by exact_mod_cast hg
  have w : 2000000*n ≤ width n := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 1000*n)).mpr
    nlinarith
  have wl : 1000 ≤ width n := by omega
  have hi := Nat.lt_mul_div_succ (2^n) (show 0 < 1000*n by positivity)
  change 2^n < 1000*n*(width n+1) at hi
  have lo : 2^n ≤ 2000*n*width n := by nlinarith
  exact ⟨hn,lo,Nat.mul_div_le _ _,by nlinarith [Nat.mul_le_mul_right (width n) w],wl⟩

variable {n : ℕ}
def Filled (p : ℕ → Prop) (n : ℕ) :=
  ∀ x, 2^n ≤ x → x ≤ 3*2^n → ∃ k, x < k ∧ k ≤ x+width n/2 ∧ p k

theorem prime_fill (h : Row n) (hp : Plenty n) : Filled Nat.Prime n := by
  intro x hx hu
  have h1 : width n ≤ 2^n :=
    le_trans (Nat.le_mul_of_pos_left _ (by have := h.high;omega)) h.upper
  have h2 : 2^n ≤ 10000*n^2*(width n/2) := by
    have ha : width n ≤ 3*(width n/2) := by have := h.long;omega
    have hb : n ≤ n^2 := by nlinarith [h.high]
    have hh := Nat.mul_le_mul hb ha
    linarith only [hh,h.lower,Nat.zero_le (n^2*(width n/2))]
  have hz : (2:ℝ)^n ≤ 10000*(n:ℝ)^2*(↑(x+width n/2:ℕ) - (x:ℝ)) := by
    rw [Nat.cast_add,add_sub_cancel_left]
    exact_mod_cast h2
  obtain ⟨P,hc,hs⟩ := hp _ _ (by exact_mod_cast hx) (by
    exact_mod_cast (show x+width n/2 ≤ 4*2^n by omega)) hz
  obtain ⟨p,hp'⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨hpr,hl,hh⟩ := hs p hp'
  exact ⟨p,by exact_mod_cast hl,by exact_mod_cast hh,hpr⟩

theorem square_fill (h : Row n) : Filled IsSquare n := by
  intro x _ hu
  have hl := h.long
  have hi : 2*x.sqrt + 1 ≤ width n/2 := by
    by_contra! hn
    have : width n ≤ 4*x.sqrt+2 := by omega
    have ht := Nat.pow_le_pow_left this 2
    nlinarith [h.big,Nat.sqrt_le' x,show x.sqrt ≤ x.sqrt^2 by exact Nat.le_self_pow (by decide) _]
  refine ⟨(x.sqrt+1)^2,Nat.lt_succ_sqrt' x,?_,⟨x.sqrt+1,sq _⟩⟩
  nlinarith [Nat.sqrt_le' x]

end Trial
end RareRepeats
