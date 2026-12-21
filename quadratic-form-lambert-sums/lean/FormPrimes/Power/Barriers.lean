module

public import FormPrimes.Power.Potential

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

/-- Keep the intersection with each forbidden set at level j below j.
The number of forbidden sets is allowed to grow geometrically. -/
theorem barriers {ι : Type} (I : ℕ → Finset ι) (E : ι → Finset ℕ)
    {P : Finset ℕ} {s K : ℕ} {B : ℝ} (hB : 1 ≤ B)
    (hI : ∀ j ∈ Icc 1 s, ((I j).card:ℝ) ≤ (B/4)^j)
    (he : ∀ j ∈ Icc 1 s, ∀ i ∈ I j, (E i).card ≤ K)
    (hP : (s:ℝ) + 2 * (s+1) * K * B < P.card) :
    ∃ S ⊆ P, S.card = s ∧ ∀ j ∈ Icc 1 s, ∀ i ∈ I j, (S ∩ E i).card < j := by
  let G := (Icc 1 s).sigma I
  let w (t : (j : ℕ) × ι) := 1 / B^t.1
  let L (t : (j : ℕ) × ι) := E t.2
  have hb := lt_of_lt_of_le zero_lt_one hB
  have hw (t) (_ : t ∈ G) : 0 ≤ w t := by unfold w; positivity
  have h0 : ∑ t ∈ G, w t ≤ 1/2 := by
    unfold G
    rw [sum_sigma]
    have hh : ∑ j ∈ Icc 1 s, (1/4:ℝ)^j ≤ 1/2 := by
      have hg := (summable_geometric_of_lt_one (r:=(1/4:ℝ)) (by norm_num) (by norm_num)
        ).sum_le_tsum (insert 0 (Icc 1 s)) (fun _ _ => by positivity)
      rw [sum_insert (by simp),pow_zero,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hg
      linarith
    refine le_trans (sum_le_sum ?_) hh
    intro j hj
    simp only [w,sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ (pow_pos hb _)]
    exact (hI j hj).trans_eq (by rw [← mul_pow,one_div,inv_mul_eq_div])
  obtain ⟨S,hs,hc,ht⟩ := Potential.choose hB hw (E:=L) (fun t h =>
    he _ (mem_sigma.mp h).1 _ (mem_sigma.mp h).2) h0 hP
  refine ⟨S,hs,hc,fun j hj i hi => ?_⟩
  have hh : w ⟨j,i⟩ * B^(S ∩ E i).card < 1 :=
    lt_of_le_of_lt (single_le_sum (f:=fun t => w t * B ^ (S ∩ L t).card)
      (fun t h => mul_nonneg (hw t h) (by positivity)) (mem_sigma.mpr ⟨hj,hi⟩)) ht
  simp only [w,one_div,inv_mul_lt_iff₀ (pow_pos hb _),mul_one] at hh
  exact lt_of_not_ge fun h => hh.not_ge (pow_le_pow_right₀ hB h)

end PowerClasses
