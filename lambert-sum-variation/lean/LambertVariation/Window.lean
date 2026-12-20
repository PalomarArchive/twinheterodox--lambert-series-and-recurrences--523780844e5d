module

public import LambertVariation.Ladder

@[expose] public section
noncomputable section
namespace LambertVariation.Ladder
open Finset Real Sieve Filter
open scoped Classical

def depth (N H : ℕ) := 10*(N+1)*(N*H)^2
def rate (N H k : ℕ) := 200000*(k+1)*depth N H

variable {N H k D i : ℕ} {τ p : ℝ} (L : Ladder)

structure Window (L : Ladder) (i N H k D : ℕ) (p τ : ℝ) : Prop where
  pos : 1 ≤ τ
  rest : L.low i ≤ p
  volume : 256*√τ ≤ L.y i
  clear : L.low i ≤ τ/((N:ℝ)*H)^2
  sieve : 3*exp (2*(N+1)*p) ≤ exp (τ/((N:ℝ)*H)^2)
  possible : τ/((N:ℝ)*H)^2 ≤ τ
  budget : N*((D:ℝ)*(5*exp (-(τ/((N:ℝ)*H)^2)))) ≤ 1/8
  fits : ∀ z ≤ 100000*τ, L.regime.room i k z
  bound : exp (L.z i)*(3*(length τ:ℝ)) ≤ exp (L.total i)
  long : exp (L.low i) ≤ (length τ:ℝ)

theorem length_upper (ht : 1 ≤ τ) : (length τ:ℝ) ≤ exp (65537*τ) := by
  refine (Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_
  rw [show 65537*τ=65536*τ+τ by ring,exp_add]
  nlinarith [add_one_le_exp τ,add_one_le_exp (65536*τ)]

theorem exists_window (hn : 0 < N) (hh : 0 < H) (k D : ℕ) :
    ∀ᶠ i in atTop, ∃ p τ, Window L i N H k D p τ ∧ (↑(rate N H k):ℝ)*p=L.total i := by
  let G := rate N H k
  let B := depth N H
  have hb : 0 < B := by unfold B depth;positivity
  have hg : 0 < G := by unfold G rate depth;positivity
  have hb' : (1:ℝ) ≤ B := by exact_mod_cast hb
  obtain ⟨m,hm⟩ := eventually_atTop.1 (Cube.budget (by norm_num : (0:ℝ)<1) N D)
  filter_upwards [L.lt G,L.zy 1,L.yl 1,L.higher.eventually (eventually_ge_atTop 1),
    L.higher.eventually (eventually_ge_atTop m),L.root] with i hG hy hl hi hm' hr
  let p := L.total i/G
  let τ := (B:ℝ)*p
  have hp : L.low i ≤ p := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hp' := hi.trans hp
  have he : (G:ℝ)*p = L.total i := mul_div_cancel₀ _ (by positivity)
  have ht : p ≤ τ := le_mul_of_one_le_left (by linarith) hb'
  have ht' := hp'.trans ht
  have he' : 200000*((k:ℝ)+1)*τ = L.total i := by
    unfold G rate at he
    push_cast at he
    rw [mul_assoc] at he
    exact he
  have hτ : 200000*τ ≤ L.total i := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (show 0 ≤ τ by linarith)]
  have hc : τ/((N:ℝ)*H)^2 = 10*(N+1)*p := by
    rw [div_eq_iff (by positivity)]
    unfold τ B depth
    push_cast;ring
  have hc' : p ≤ τ/((N:ℝ)*H)^2 := by rw [hc];nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  have ht'' := hp.trans hc'
  refine ⟨p,τ,⟨ht',hp,?_,ht'',?_,?_,?_,?_,?_,?_⟩,he⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith : τ ≤ L.total i))
      (by norm_num)) hr
  · refine (mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ exp 2 by linarith [add_one_le_exp 2])
      (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp,hc]
    nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  · exact div_le_self (by linarith) (one_le_pow₀ (by exact_mod_cast Nat.mul_pos hn hh))
  · simpa using hm _ (hm'.trans ht'')
  · intro z hz
    change (k:ℝ)*z ≤ L.total i
    nlinarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) k)]
  · have hd : 3*(length τ:ℝ) ≤ exp 2 * exp (65537*τ) :=
      mul_le_mul (by linarith [add_one_le_exp 2]) (length_upper ht') (by positivity) (by positivity)
    refine (mul_le_mul_of_nonneg_left hd (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith
  · exact (exp_le_exp.mpr (by linarith : L.low i ≤ 65536*τ)).trans (length_lb _)

end LambertVariation.Ladder
