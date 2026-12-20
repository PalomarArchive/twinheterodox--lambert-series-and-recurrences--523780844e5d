module

public import ReciprocalMass.Bills
public import ReciprocalMass.Scale
public import ReciprocalMass.Restricted

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real Scale
open scoped Classical

variable {S : Finset ℕ} {x t : ℝ}

theorem divisor_square (hx : 1 ≤ x) (hs : ∀ d ∈ S, 0 < d ∧ (d:ℝ) ≤ x) :
    ∑ d ∈ S, (#d.divisors:ℝ)/d ≤ (1+log x)^2 := by
  let A := Icc 1 ⌊x⌋₊
  let I := S.sigma Nat.divisors
  let f (u : Σ _ : ℕ, ℕ) := (u.2,u.1 / u.2)
  let g (u : ℕ × ℕ) := (1:ℝ)/u.1*(1/u.2)
  have hf (u) (hu : u ∈ I) : (f u).1 * (f u).2 = u.1 :=
    Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hu).2).1
  have hi : Set.InjOn f ↑I := by
    rintro ⟨d,m⟩ hd ⟨e,k⟩ he h
    have h₁ := (hf _ hd).symm.trans ((congrArg (fun u : ℕ × ℕ => u.1*u.2) h).trans (hf _ he))
    have h₂ : m = k := congrArg Prod.fst h
    change d = e at h₁
    subst d m
    rfl
  have ha : I.image f ⊆ A ×ˢ A := by
    intro u hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    have hh := hs _ (mem_sigma.mp hw).1
    rw [← hf _ hw] at hh
    have h₁ := Nat.pos_of_mul_pos_right hh.1
    have h₂ := Nat.pos_of_mul_pos_left hh.1
    have ht := Nat.le_floor hh.2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨h₁,(Nat.le_mul_of_pos_right _ h₂).trans ht⟩,
      mem_Icc.mpr ⟨h₂,(Nat.le_mul_of_pos_left _ h₁).trans ht⟩⟩
  have hc : ∑ u ∈ I.image f, g u = ∑ d ∈ S, (#d.divisors:ℝ)/d := by
    rw [sum_image hi]
    trans ∑ u ∈ I, (1:ℝ)/u.1
    · refine sum_congr rfl fun u hu => ?_
      unfold g
      rw [div_mul_div_comm,one_mul,← Nat.cast_mul,hf _ hu]
    rw [sum_sigma]
    simp [div_eq_mul_inv]
  rw [← hc]
  refine (sum_le_sum_of_subset_of_nonneg ha (by intros; unfold g; positivity)).trans ?_
  have hb : ∑ i ∈ A, 1/(i:ℝ) ≤ 1+log x := by
    have h := harmonic_floor_le_one_add_log x hx
    rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h
    simpa only [A,Rat.cast_inv,Rat.cast_natCast,one_div] using h
  rw [sum_product]
  simp only [g,← mul_sum,← sum_mul,← sq]
  exact pow_le_pow_left₀ (by positivity) hb _

theorem many (ht : 1000 ≤ t) (hs : ∀ d ∈ S,
    0 < d ∧ (d:ℝ) ≤ radius t ∧ 10*t < (#d.primeFactors:ℝ)) :
    ∑ d ∈ S, unitMass d ≤ exp (-3*t) := by
  have hd (d : ℕ) (h : d ∈ S) : exp (6*t) ≤ (#d.divisors:ℝ) := by
    obtain ⟨h₀,_,hω⟩ := hs d h
    have he : 2^d.primeFactors.card ≤ #d.divisors := by
      rw [Nat.card_divisors h₀.ne',← prod_const]
      apply prod_le_prod
      intro p hp
      exact Nat.succ_le_succ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (show p ∈ d.factorization.support by simpa using hp)))
    refine le_trans ?_ (show (2:ℝ)^d.primeFactors.card ≤ #d.divisors by exact_mod_cast he)
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow]
    nlinarith [log_two_gt_d9,Nat.cast_nonneg (α := ℝ) d.primeFactors.card]
  rw [← mul_le_mul_iff_right₀ (exp_pos (6*t)),mul_sum,← exp_add,show 6*t + -3*t = 3*t by ring]
  refine le_trans (sum_le_sum ?_) ((divisor_square (radius_gt t).le (S := S)
    fun d h => ⟨(hs _ h).1,(hs _ h).2.1⟩).trans ?_)
  · intro d h
    rw [unitMass,mul_one_div]
    exact div_le_div_of_nonneg_right (hd d h) (by positivity)
  rw [radius,log_exp,show 3*t = t+t+t by ring,exp_add,exp_add]
  have h₀ : 4 ≤ exp t := by linarith [add_one_le_exp t]
  nlinarith only [h₀,mul_le_mul_of_nonneg_right h₀ (sq_nonneg (exp t))]

end ReciprocalMass.Sieve
