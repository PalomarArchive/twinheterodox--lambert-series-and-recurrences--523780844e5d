module

public import RareRepeats.Stretch

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
open Mesh Real
variable {N H r X A B : ℕ} {P : Finset ℕ}

theorem District.limit (h : District H r N) :
    (H:ℝ)^2 * log (↑(8*2^r:ℕ):ℝ) ≤ time N := by
  have he := h.rate (8*2^r) (by positivity) le_rfl
  apply le_trans (mul_le_mul_of_nonneg_left he (sq_nonneg (H:ℝ)))
  refine le_trans ?_ h.distance
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) H]) (by positivity)

theorem District.wheel_small (h : District H r N) (hp : Primes H P) (hc : P.card ≤ 10)
    (hu : ∀ p ∈ P, p ≤ 4*2^r) : (wheel H P:ℝ) ≤ exp (time N) := by
  have hh := hp.pos
  have hf : 0 < F H := Nat.factorial_pos _
  have he := h.rate ((F H)^2) (by positivity) (by have := h.hF;omega)
  have ht : log (packet P) ≤ 20*r := by
    unfold packet
    rw [Nat.cast_prod,log_prod (fun p hp' => by exact_mod_cast (hp.prime _ hp').ne_zero)]
    refine le_trans (sum_le_sum (g:=fun _ => 2*(r:ℝ))
      (fun p hp' => h.rate p (hp.prime _ hp').pos (by have := hu p hp';omega))) ?_
    rw [sum_const,nsmul_eq_mul]
    nlinarith [show (P.card:ℝ) ≤ 10 by exact_mod_cast hc]
  unfold wheel
  rw [← log_le_iff_le_exp (by positivity),Nat.cast_mul,log_mul (by positivity) (by positivity),
    Nat.cast_pow (packet P), log_pow]
  norm_num at he ⊢
  linarith [h.long,Nat.cast_nonneg (α:=ℝ) r]

theorem District.choose (h : District H r N) (hs : Dim H) (hX : 2^r*N ≤ X)
    (hX' : X ≤ 3*(2^r*N)) (hc : P.card ≤ 10)
    (hu : ∀ p ∈ P, Nat.Prime p ∧ 2^r < p ∧ p ≤ 4*2^r) :
    ∃ Y ∈ Ico (13*X/10) (13*X/10+N/(200*r^2)), Pick H P Y (8*2^r) (X/4) := by
  have hp : Primes H P := ⟨hs.1,fun _ hp => (hu _ hp).1,
    fun _ hp => h.hH.trans_lt (hu _ hp).2.1⟩
  have hn : 2*H ≤ N := h.hH.trans h.size
  have h2 := le_trans (Nat.le_mul_of_pos_left _ (show 0 < 2^r by positivity)) hX
  have h3 := Nat.mul_le_mul_right N h.hH
  have ht := hs.1
  apply hp.pick h.clock h.reach (h.wheel_small hp hc (fun _ h => (hu _ h).2.2))
    (h.top (h.patch hX hX')) _ h.limit
  have hl : 4*H ≤ 2*H*N := by nlinarith
  omega

end Trial
end RareRepeats
