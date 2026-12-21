module

public import RareRepeats.District

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
open Mesh Real
variable {N H r X A B : ℕ}

theorem District.reach (h : District H r N) :
    exp (65536*time N) ≤ ((N/(200*r^2):ℕ):ℝ) := by
  have hr := h.hr
  have ht : (1:ℝ) ≤ exp (65536*time N) :=
    one_le_exp_iff.mpr (by linarith [h.clock])
  have h1 : exp (65536*time N) * (400*(r:ℝ)^2) ≤ N := by
    have hn := h.pos
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_exp]
    have he := h.rate (400*r^2) (by positivity) (by have := h.grow;omega)
    push_cast at he
    have hl := h.long
    unfold time at *
    linarith
  have hd : N < 200*r^2*(N/(200*r^2)+1) := Nat.lt_mul_div_succ _ (by positivity)
  have hd' : (N:ℝ) < 200*(r:ℝ)^2*((↑(N/(200*r^2):ℕ):ℝ)+1) := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 200*(r:ℝ)^2)
  linarith only [h1,hd',mul_le_mul_of_nonneg_left ht (sq_nonneg (r:ℝ))]

theorem District.patch (h : District H r N) (hX : 2^r*N ≤ X) (hX' : X ≤ 3*(2^r*N)) :
    Patch N r X (13*X/10) (N/(200*r^2)) := by
  have hn := h.grow.trans h.size
  have hr := h.hr
  have h2 : N ≤ X := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hX
  have hr2 : 1 ≤ r^2 := Nat.one_le_pow 2 r (by omega)
  have h3 := Nat.mul_div_le N (200*r^2)
  have h4 : N/(200*r^2) ≤ N := Nat.div_le_self ..
  have h5 := Nat.mul_le_mul_right (N/(200*r^2)) hr2
  refine ⟨h.pos,hX,hX',by omega,?_,?_⟩
  · linarith only [h3,h5,h2,Nat.div_mul_le_self (13*X) 10,hn,hr2]
  linarith only [h3,hn,Nat.zero_le (r^2)]

theorem District.top (h : District H r N) (p : Patch N r X A B) :
    ((A+B+X/4:ℕ):ℝ) ≤ exp (100000*time N) := by
  have hh : A+B+X/4 ≤ (8*2^r)*N := by
    rw [mul_assoc]
    have := p.right
    have := p.small
    omega
  have hn := h.pos
  refine le_trans (Nat.cast_le.mpr hh) ?_
  rw [Nat.cast_mul,← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity)]
  have ha := h.rate (8*2^r) (by positivity) le_rfl
  have hl := h.long
  unfold time at *
  linarith

end Trial
end RareRepeats
