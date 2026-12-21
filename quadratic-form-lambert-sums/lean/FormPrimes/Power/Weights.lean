module

public import FormPrimes.Power.Chunks

@[expose] public section
noncomputable section
namespace PowerClasses.Sieve
open Finset Real
open scoped Classical

variable {D S : Finset ℕ} {A : ℝ} {d f : ℕ}

def weight (A : ℝ) (d : ℕ) := A ^ d.primeFactors.card

theorem weight_mul (hA : 1 ≤ A) (hf : 0 < f) (hd : 0 < d) :
    weight A (f*d) ≤ weight A f * weight A d := by
  unfold weight
  rw [Nat.primeFactors_mul hf.ne' hd.ne',← pow_add]
  exact pow_le_pow_right₀ hA (card_union_le ..)

theorem weight_sum (hs : ∀ p ∈ S, Nat.Prime p)
    (hd : 0 < d) (hf : d.primeFactors ⊆ S) :
    weight (A+1) d = ∑ X ∈ S.powerset, if packet X ∣ d then A^X.card else 0 := by
  have he : S.powerset.filter (fun X => packet X ∣ d) = d.primeFactors.powerset := by
    ext X
    rw [mem_filter,mem_powerset,mem_powerset]
    constructor
    · rintro ⟨hx,h⟩
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨hs p (hx hp),(dvd_prod_of_mem id hp).trans h,hd.ne'⟩
    · intro hx
      exact ⟨hx.trans hf,dvd_trans (prod_dvd_prod_of_subset _ _ _ hx)
        (Nat.prod_primeFactors_dvd _)⟩
  rw [← sum_filter,he,weight,← prod_const,prod_add_one]
  simp

theorem Closed.weighted (h : Closed D) (hs : ∀ p ∈ S, Nat.Prime p)
    (hf : ∀ d ∈ D, d.primeFactors ⊆ S) (hA : 1 ≤ A) :
    ∑ d ∈ D, weight A d / d ≤ exp ((A+1)*harmonic S) := by
  have ha : 0 ≤ A-1 := by linarith
  have hw : ∀ d ∈ D,
      weight A d = ∑ X ∈ S.powerset, if packet X ∣ d then (A-1)^X.card else 0 := by
    intro d hd
    simpa only [sub_add_cancel] using weight_sum (A:=A-1) hs (h.pos d hd) (hf d hd)
  have hn : 0 ≤ harmonic D := sum_nonneg fun _ _ => by positivity
  calc
    _ = ∑ X ∈ S.powerset, (A-1)^X.card * harmonic (D.filter fun d => packet X ∣ d) := by
      unfold harmonic
      simp only [sum_filter,mul_sum,mul_ite,mul_zero,mul_one_div]
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [hw d hd,sum_div]
      exact sum_congr rfl fun X _ => by split <;> simp
    _ ≤ (∏ p ∈ S, ((A-1)*(1/(p:ℝ))+1)) * harmonic D := by
      rw [prod_add_one,sum_mul]
      apply sum_le_sum
      intro X _
      have he : ∏ p ∈ X, ((A-1)*(1/(p:ℝ))) = (A-1)^X.card * (1/(packet X:ℝ)) := by
        simp [packet,prod_mul_distrib]
      rw [he,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.multiples _) (by positivity)
    _ ≤ (∏ p ∈ S, exp ((A-1)*(1/(p:ℝ)))) * exp (2*harmonic S) := by
      exact mul_le_mul (prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => add_one_le_exp _)
        (h.harmonic_le hs hf) hn (by positivity)
    _ = _ := by
      rw [← exp_sum,← exp_add,← mul_sum]
      unfold harmonic
      congr 1
      ring


theorem Closed.weighted_multiples (h : Closed D) (hs : ∀ p ∈ S, Nat.Prime p)
    (hf : ∀ d ∈ D, d.primeFactors ⊆ S) (hA : 1 ≤ A) (h0 : 0 < f) :
    ∑ d ∈ D with f ∣ d, weight A d / d ≤
      weight A f / f * exp ((A+1)*harmonic S) := by
  have ha : 0 < A := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.weighted hs hf hA)
    (by unfold weight; positivity))
  rw [mul_sum]
  apply pack (fun d => d/f)
  · intro d hd
    obtain ⟨ht,hu⟩ := mem_filter.mp hd
    exact h.div d ht _ (Nat.div_dvd_of_dvd hu)
  · intro i hi j hj he
    exact (Nat.div_mul_cancel (mem_filter.mp hi).2).symm.trans
      ((congrArg (· * f) he).trans (Nat.div_mul_cancel (mem_filter.mp hj).2))
  · intro d hd
    obtain ⟨ht,hu⟩ := mem_filter.mp hd
    have he := Nat.mul_div_cancel' hu
    have hn := h.pos d ht
    have hv : 0 < d/f := Nat.div_pos (Nat.le_of_dvd hn hu) h0
    rw [div_mul_div_comm,← Nat.cast_mul,he]
    exact div_le_div_of_nonneg_right (by simpa only [he] using weight_mul hA h0 hv)
      (by positivity)
  · intro _ _
    unfold weight
    positivity

end PowerClasses.Sieve
