module

public import FormPrimes.Power.DrawProducts

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

/-- The multiplicative large sieve, with zero starting offset and with
the weights q/φ(q) dropped. R. C. Vaughan, The large sieve, Theorem 4. -/
def LargeSieve (C : ℝ) : Prop :=
  ∀ N F : ℕ, 0 < N → 0 < F → ∀ I : Finset Tone, (∀ x ∈ I, x.level ≤ F) →
    ∀ a : ℕ → ℂ, ∑ x ∈ I, ‖∑ n ∈ Icc 1 N, a n * x.atNat n‖^2 ≤
      C * (N + (F:ℝ)^2) * ∑ n ∈ Icc 1 N, ‖a n‖^2

variable {C Z F : ℝ} {P : Finset ℕ} {k l N : ℕ} {I : Finset Tone}

theorem LargeSieve.raw (H : LargeSieve C) (hc : 0 ≤ C)
    (hP : P.Nonempty) (hp : ∀ p ∈ P, Nat.Prime p)
    (ht : ∀ p ∈ P, p ≤ N) (hn : 0 < N) (hF : 1 ≤ F)
    (hI : ∀ x ∈ I, (x.level:ℝ) ≤ F) (k : ℕ) :
    ∑ x ∈ I, bias P x ^ (2*k) ≤
      C * ((N:ℝ)^k + F^2) * (k:ℝ)^k / (P.card:ℝ)^k := by
  have hl := H (N^k) ⌊F⌋₊ (pow_pos hn _) (Nat.floor_pos.mpr hF) I
    (fun x hx => Nat.le_floor (hI x hx)) (fun n => ((Draws.paths P k n).card:ℂ))
  have hb : (∑ x ∈ I, ‖∑ p ∈ P, x.atNat p‖ ^ (2*k)) ≤
      C * ((N:ℝ)^k + F^2) * ((k:ℝ)^k*(P.card:ℝ)^k) := by
    simp only [Draws.moment_eq hp ht,norm_pow,← pow_mul,Nat.mul_comm k 2,Nat.cast_pow] at hl
    refine hl.trans (mul_le_mul ?_ (Draws.l2 hp ht k)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (pow_le_pow_left₀ (by positivity) (Nat.floor_le (zero_le_one.trans hF)) _)) hc
  have hpos : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr hP
  simp only [bias,div_pow,← sum_div]
  rw [two_mul k,pow_add,div_mul_eq_div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) (by positivity)
  simpa only [two_mul k,pow_add,mul_assoc] using hb

theorem LargeSieve.moment (H : LargeSieve C) (hc : 0 ≤ C)
    (hP : P.Nonempty) (hp : P ⊆ window Z) (hz : 1 < Z) (hF : 1 ≤ F)
    (hI : ∀ x ∈ I, (x.level:ℝ) ≤ F) (hb : F^2 ≤ (2*Z)^k) (hl : 2*k ≤ l) :
    ∑ x ∈ I, bias P x ^ l ≤ 2*C*(2*Z*k/P.card)^k := by
  have hn : 0 < ⌊2*Z⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hz' : 0 < Z := by linarith
  have hx := H.raw hc hP (fun p h => (inWindow (hp h)).1)
    (fun p h => Nat.le_floor (inWindow (hp h)).2.2) hn hF hI k
  refine le_trans (sum_le_sum fun x _ => pow_le_pow_of_le_one (bias_nn P x)
    (bias_le P x) hl) (hx.trans ?_)
  have he := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (show 0 ≤ 2*Z by positivity)) k
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add he hb) hc)
      (by positivity)) (by positivity)) ?_
  rw [div_pow,mul_pow]
  exact le_of_eq (by ring)

end PowerClasses
