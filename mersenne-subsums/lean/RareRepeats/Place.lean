module

public import RareRepeats.Plenty

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
open Mesh
variable {X N A B i j r : ℕ}

structure Patch (N r X A B : ℕ) : Prop where
  pos : 0 < N
  big : 2^r * N ≤ X
  small : X ≤ 3*(2^r*N)
  left : 129*X ≤ 100*A
  right : 100*(A+B+4) ≤ 140*X
  short : 100*r^2*(B+4) ≤ N

def Far (N r i j : ℕ) := N ≤ r^2*(j-i)

theorem Patch.width (h : Patch N r X A B) (hi : Window N i) (hj : Window N j)
    (hij : Far N r i j) :
    2^r ≤ 10000*(r:ℝ)^2*((A:ℝ)/i - ((A+B+4:ℕ):ℝ)/j) := by
  have hn := h.pos
  unfold Window at hi hj
  unfold Far at hij
  have hlt : i < j := by
    by_contra! hw
    rw [Nat.sub_eq_zero_of_le hw,mul_zero] at hij
    omega
  have h1 : i*j ≤ 4*N*N := calc
    _ ≤ 2*N*(2*N) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring
  have h2 : N ≤ X := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h.big
  have h3 : 100*r^2*(B+4)*i ≤ 2*X*N := calc
    _ ≤ N*(2*X) := Nat.mul_le_mul h.short (by omega)
    _ = _ := by ring
  have h4 := Nat.mul_le_mul_left A hij
  have h5 : X*N ≤ A*N := Nat.mul_le_mul_right _ (by have := h.left;omega)
  have h6 := Nat.mul_le_mul_left (2^r) h1
  have h7 := Nat.mul_le_mul_right N h.big
  have h8 := Nat.mul_le_mul_left (A*r^2) (Nat.sub_add_cancel hlt.le).le
  have h9 := Nat.mul_le_mul_left (A*r^2) (Nat.sub_add_cancel hlt.le).ge
  have hl : 2^r*i*j + 10000*r^2*(A+B+4)*i ≤ 10000*r^2*A*j := by
    linarith only [h3,h4,h5,h6,h7,h8,h9,Nat.zero_le (X*N)]
  have ip : 0 < i := by omega
  have jp := ip.trans hlt
  field_simp
  push_cast
  have hh : (2:ℝ)^r*i*j + 10000*(r:ℝ)^2*(A+B+4)*i ≤ 10000*(r:ℝ)^2*A*j := by
    exact_mod_cast hl
  linarith only [hh]

end Trial
end RareRepeats
