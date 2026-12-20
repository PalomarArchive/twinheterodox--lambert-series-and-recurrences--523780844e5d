module

public import ReciprocalMass.Price
public import ReciprocalMass.Harmonic
public import ReciprocalMass.Divisors

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real Chebyshev
open scoped Classical

variable {S : Finset ℕ} {x a b : ℝ}

theorem small_primes (hx : 0 ≤ x) (hp : ∀ p ∈ S, Nat.Prime p ∧ (p:ℝ) ≤ x) :
    ∑ p ∈ S, log (p:ℝ) ≤ 3*x := by
  refine le_trans ?_ ((theta_le_log4_mul_x hx).trans
    (mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]) hx))
  rw [theta_eq_sum_primesLE]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun p h _ => log_nonneg ?_
  · intro p h
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hp _ h).2,(hp _ h).1⟩
  · exact_mod_cast (Nat.prime_of_mem_primesLE h).one_le

theorem prime_interval (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hp : ∀ p ∈ S, Nat.Prime p ∧ (p:ℝ) ≤ x ∧ a ≤ p ∧ b ≤ log p) :
    (∑ p ∈ S, 1/(p:ℝ)) * (a*b) ≤ 3*x := by
  rw [sum_mul]
  refine le_trans (sum_le_sum ?_) (small_primes hx fun p h => ⟨(hp _ h).1,(hp _ h).2.1⟩)
  intro p h
  obtain ⟨_,_,hap,hbp⟩ := hp _ h
  rw [one_div,← mul_assoc]
  exact (mul_le_of_le_one_left hb.le (by
    rw [inv_mul_le_iff₀ (ha.trans_le hap),mul_one]; exact hap)).trans hbp

theorem prime_steps (m : ℕ) (hp : ∀ p ∈ S, Nat.Prime p ∧ (p:ℝ) ≤ exp (m+1)) :
    ∑ p ∈ S, 1/(p:ℝ) ≤ 3 + 9 * ∑ k ∈ Ico 1 (m+1), 1/(k:ℝ) := by
  induction m generalizing S with
  | zero =>
    simp only [Nat.cast_zero,zero_add] at hp
    simp only [zero_add,Ico_self,sum_empty,mul_zero,add_zero]
    have hs : S ⊆ Icc 1 3 := by
      intro p h
      have hu : (p:ℝ) ≤ 3 := (hp _ h).2.trans (by linarith [exp_one_lt_d9])
      exact mem_Icc.mpr ⟨(hp _ h).1.one_le,by exact_mod_cast hu⟩
    calc
      _ ≤ ∑ _ ∈ S, (1:ℝ) := sum_le_sum fun p h => one_div_le_one_div_of_le
        (by norm_num) (show (1:ℝ) ≤ p from by exact_mod_cast (hp _ h).1.one_le) |>.trans (by norm_num)
      _ ≤ 3 := by simpa using (show (#S:ℝ) ≤ 3 from by
          exact_mod_cast (card_le_card hs).trans (by decide : #(Icc (1:ℕ) 3) ≤ 3))
  | succ m ih =>
    let k : ℝ := ↑(m+1:ℕ)
    have hk : 0 < k := by unfold k; positivity
    let P (p : ℕ) := (p:ℝ) ≤ exp k
    rw [← sum_filter_add_sum_filter_not S P,sum_Ico_succ_top (by omega : 1 ≤ m+1)]
    have h₁ := ih (S := S.filter P) fun p h => ⟨(hp _ (mem_filter.mp h).1).1, by
      simpa only [P,k,Nat.cast_add,Nat.cast_one] using (mem_filter.mp h).2⟩
    have h₂ : (∑ p ∈ S.filter (fun p => ¬ P p), 1/(p:ℝ)) * (exp k*k) ≤ 3*exp (k+1) := by
      apply prime_interval (by positivity) (by positivity) hk
      intro p h
      obtain ⟨h',h''⟩ := mem_filter.mp h
      have hlow := le_of_not_ge h''
      exact ⟨(hp _ h').1,(hp _ h').2,hlow,(le_log_iff_exp_le (by
        exact (exp_pos k).trans_le hlow)).mpr hlow⟩
    rw [exp_add] at h₂
    have h₃ : ∑ p ∈ S.filter (fun p => ¬ P p), 1/(p:ℝ) ≤ 9/k := by
      rw [le_div_iff₀ hk,← mul_le_mul_iff_right₀ (exp_pos k)]
      nlinarith only [h₂,mul_le_mul_of_nonneg_left
        (show exp 1 ≤ 3 by linarith [exp_one_lt_d9]) (exp_pos k).le]
    change _ ≤ 3+9*(_+1/k)
    exact (add_le_add h₁ h₃).trans (by apply le_of_eq; ring)

theorem prime_sum (hx : 1 ≤ x) (hp : ∀ p ∈ S, Nat.Prime p ∧ (p:ℝ) ≤ exp x) :
    ∑ p ∈ S, 1/(p:ℝ) ≤ 30+9*log x := by
  have hx' : 0 < x := by linarith
  let m := ⌊x⌋₊
  have hh := prime_steps m (S := S) fun p h =>
    ⟨(hp _ h).1,(hp _ h).2.trans (exp_le_exp.mpr (Nat.lt_floor_add_one _).le)⟩
  have hi := (Example.sum_inv (a := 1) (b := m+1) (by decide) (by omega)).2
  have he : (↑(m+1:ℕ):ℝ) ≤ 2*x := by
    rw [Nat.cast_add,Nat.cast_one]; linarith [show (m:ℝ) ≤ x from Nat.floor_le hx'.le]
  have hl := log_le_log (by positivity) he
  rw [log_mul (by norm_num) hx'.ne'] at hl
  rw [Nat.cast_one,log_one,div_one] at hi
  linarith only [hh,hi,hl,log_two_lt_d9]

end ReciprocalMass.Sieve
