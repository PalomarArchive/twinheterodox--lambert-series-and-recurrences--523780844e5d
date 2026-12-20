module

public import ReciprocalMass.Primes

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real
open scoped Classical

variable {S U : Finset ℕ} {J D Z Y v : ℕ} {t x : ℝ}

def band (D Y : ℕ) := (Nat.primesLE Y).filter (fun p => D < p)

theorem mem_band {p : ℕ} : p ∈ band D Y ↔ p.Prime ∧ D < p ∧ p ≤ Y := by
  simp only [band,mem_filter,Nat.mem_primesLE]
  tauto

theorem band_safe (h : 2*J ≤ D) (Y : ℕ) : Safe J Y (band D Y) := by
  have h' (p) (hp : p ∈ band D Y) := mem_band.mp hp
  exact ⟨fun p hp => ⟨(h' _ hp).1,by have := (h' _ hp).2.1; omega,(h' _ hp).2.2⟩,
    fun p hp => h.trans (h' _ hp).2.1.le⟩

theorem band_mono (D : ℕ) (h : Z ≤ Y) : band D Z ⊆ band D Y := fun _ hp => by
  obtain ⟨hp',hl,hu⟩ := mem_band.mp hp
  exact mem_band.mpr ⟨hp',hl,hu.trans h⟩

theorem raw_bill (J D : ℕ) (ht : 1 ≤ t) (hz : (Z:ℝ) ≤ exp (2*t)) :
    bill J (band D Z) ≤ 2*J*(30+9*log (2*t)) := by
  refine mul_le_mul_of_nonneg_left (prime_sum (by linarith) ?_) (by positivity)
  intro p hp
  obtain ⟨hp',_,hu⟩ := mem_band.mp hp
  exact ⟨hp',(show (p:ℝ) ≤ Z by exact_mod_cast hu).trans hz⟩

theorem card_omega (hv : 0 < v) : (#v.primeFactors:ℝ) ≤ 2*log v := by
  have hp : 2^v.primeFactors.card ≤ v := by
    refine le_trans ?_ (Nat.le_of_dvd hv (Nat.prod_primeFactors_dvd v))
    rw [← prod_const]
    exact prod_le_prod fun p h => (Nat.mem_primeFactors.mp h).1.two_le
  have hl := log_le_log (by positivity) (show (2:ℝ)^v.primeFactors.card ≤ v by exact_mod_cast hp)
  rw [log_pow] at hl
  nlinarith [log_two_gt_d9,Nat.cast_nonneg (α := ℝ) v.primeFactors.card]

theorem sparse (hx : 0 < x) (hs : ∀ p ∈ S, x ≤ p) :
    (∑ p ∈ S, 1/(p:ℝ)) * x ≤ (#S:ℝ) := by
  rw [sum_mul]
  refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) ?_) (by simp)
  intro p hp
  rw [one_div,inv_mul_le_iff₀ (hx.trans_le (hs p hp)),mul_one]
  exact hs _ hp

theorem large_bill (hj : 8*(J:ℝ) ≤ exp t) (hv : 0 < v) (hx : (v:ℝ) ≤ exp (exp t))
    (hz : ∀ p ∈ v.primeFactors, exp (2*t) ≤ p) (S : Finset ℕ) :
    exp (bill J (S ∩ v.primeFactors)) ≤ 2 := by
  have h := sparse (exp_pos (2*t)) (S := S ∩ v.primeFactors) fun p hp =>
    hz _ (mem_inter.mp hp).2
  have hc : (#(S ∩ v.primeFactors):ℝ) ≤ 2*exp t := by
    refine le_trans ?_ ((card_omega hv).trans (mul_le_mul_of_nonneg_left
      ((log_le_iff_le_exp (by positivity)).mpr hx) (by norm_num)))
    exact_mod_cast card_le_card inter_subset_right
  rw [two_mul,exp_add,← mul_assoc] at h
  have hs := (mul_le_mul_iff_left₀ (exp_pos t)).mp (h.trans hc)
  rw [← exp_log (by norm_num : (0:ℝ) < 2),exp_le_exp]
  unfold bill
  have hl := mul_le_mul_of_nonneg_left hj (show 0 ≤ ∑ p ∈ S ∩ v.primeFactors, 1/(p:ℝ)
    by positivity)
  linarith only [hs,hl,log_two_gt_d9]

theorem late_bill (ht : 0 < t) (hd : 1 < D) (hd' : 60000*t ≤ D * log D)
    (hv : (#v.primeFactors:ℝ) ≤ 10*t) (J Y : ℕ) :
    bill J (band D Y ∩ v.primeFactors) ≤ (J:ℝ)/5 := by
  let S := band D Y ∩ v.primeFactors
  let P (p : ℕ) := (p:ℝ) ≤ 1000*t
  have hD : (1:ℝ) < D := by exact_mod_cast hd
  have h₁ : (∑ p ∈ S.filter P, 1/(p:ℝ)) * (D * log D) ≤ 3*(1000*t) := by
    apply prime_interval (by positivity) (by positivity) (log_pos hD)
    intro p hp
    obtain ⟨hp',hu⟩ := mem_filter.mp hp
    obtain ⟨hp'',hl,_⟩ := mem_band.mp (mem_inter.mp hp').1
    have he : (D:ℝ) ≤ p := by exact_mod_cast hl.le
    exact ⟨hp'',hu,he,log_le_log (by positivity) he⟩
  have hl : ∑ p ∈ S.filter P, 1/(p:ℝ) ≤ 1/20 := by
    rw [← mul_le_mul_iff_left₀ (show 0 < (D:ℝ)*log D from mul_pos (by positivity) (log_pos hD))]
    linarith only [h₁,hd']
  have hh : ∑ p ∈ S.filter (fun p => ¬P p), 1/(p:ℝ) ≤ 1/20 := by
    have he := sparse (show 0 < 1000*t by positivity) (S := S.filter (fun p => ¬P p))
      fun p hp => le_of_not_ge (mem_filter.mp hp).2
    have hc : (#(S.filter (fun p => ¬P p)):ℝ) ≤ #v.primeFactors := by
      exact_mod_cast card_le_card ((filter_subset _ S).trans inter_subset_right)
    rw [← mul_le_mul_iff_left₀ (show 0 < 1000*t by positivity)]
    linarith only [he,hc,hv,ht]
  unfold bill
  rw [← sum_filter_add_sum_filter_not S P]
  exact (mul_le_mul_of_nonneg_left (add_le_add hl hh) (by positivity : (0:ℝ) ≤ 2*J)).trans_eq
    (by ring)

end ReciprocalMass.Sieve
