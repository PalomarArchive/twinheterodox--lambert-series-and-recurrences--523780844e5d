module

public import ReciprocalMass.Delete

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real
open scoped Classical

variable {J Y v L : ℕ} {E F : Rules} {S : Finset ℕ}

theorem skip_coprime (hv : 0 < v) {p : ℕ} (hp : p.Prime) (hu : p ∉ v.primeFactors) :
    v.Coprime p := (hp.coprime_iff_not_dvd.mpr
      fun hd => hu (Nat.mem_primeFactors.mpr ⟨hp,hd,hv.ne'⟩)).symm

theorem price (h : Fits J Y E S) (hl : Complete L Y) (hs : Safe J Y S) (j : ℕ)
    (hv : 0 < v) (hy : v ≤ Y) :
    avg L (fun n => mark (v ∣ n+j) * avoid E n) ≤
      exp (bill J (S ∩ v.primeFactors)) * V L E / v := by
  let U := S \ v.primeFactors
  have hi := hs.sub (show U ⊆ S from sdiff_subset)
  have hc : ∀ p ∈ U, v.Coprime p := fun p hp =>
    skip_coprime hv (hi.1 p hp).1 (mem_sdiff.mp hp).2
  refine le_trans (avg_mono L (g := fun n => mark (v ∣ n+j) * avoid (keep E U) n)
    fun n => mul_le_mul_of_nonneg_left (avoid_mono (keep_subset ..) n) (mark_nn _)) ?_
  rw [independent_shift (h.keep U).observes.periodic hl.1 (period_divides hi.1 hl)
    (hl.2 _ hv hy) (period_coprime J Y hc)]
  exact div_le_div_of_nonneg_right (skip_le h hl hs v) (by positivity)

theorem add_rule (h : Fits J Y E S) (hl : Complete L Y) (hs : Safe J Y S) (j : ℕ)
    (hv : 0 < v) (hy : v ≤ Y) (hb : exp (bill J (S ∩ v.primeFactors)) ≤ 2)
    (h4 : 4 ≤ v) :
    V L E ≤ exp (4/(v:ℝ)) * V L (insert (j,v) E) := by
  have he : 4/(v:ℝ) = 2*(2/(v:ℝ)) := by ring
  rw [he]
  refine charge_loss (V_nn ..) (by positivity) ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact_mod_cast (show 2*2 ≤ v from h4)
  have hm : avg L (avoid E - fun n => mark (v ∣ n+j) * avoid E n) ≤ V L (insert (j,v) E) := by
    apply avg_mono
    intro n
    rw [Pi.sub_apply]
    by_cases hd : v ∣ n+j
    · rw [mark_yes hd,one_mul,sub_self]
      exact mark_nn _
    rw [mark_no hd,zero_mul,sub_zero]
    refine mark_le fun ha e he => ?_
    rcases mem_insert.mp he with rfl|he
    · exact hd
    exact ha _ he
  rw [avg_sub] at hm
  rw [div_mul_eq_mul_div]
  exact (sub_le_sub_left ((price h hl hs j hv hy).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (V_nn ..))
      (by positivity))) _).trans hm

theorem add_rules (hl : Complete L Y) (hs : Safe J Y S)
    (h : Fits J Y (F ∪ E) S)
    (hb : ∀ e ∈ F, exp (bill J (S ∩ e.2.primeFactors)) ≤ 2 ∧ 4 ≤ e.2) :
    V L E ≤ exp (∑ e ∈ F, 4/(e.2:ℝ)) * V L (F ∪ E) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert e F he ih =>
    rw [insert_union] at h
    have he' := mem_insert_self e F
    have hr := h _ (mem_insert_self ..)
    have ht := h.subset (subset_insert ..)
    have hm := add_rule ht hl hs e.1 hr.2.1 hr.2.2.1 (hb _ he').1 (hb _ he').2
    rw [sum_insert he,add_comm,exp_add,mul_assoc,insert_union]
    exact (ih ht fun f hf => hb f (mem_insert_of_mem hf)).trans
      (mul_le_mul_of_nonneg_left hm (exp_pos _).le)

theorem baseline (h : Fits J Y E S) (hl : Complete L Y) (hs : Safe J Y S)
    (hu : ∀ e ∈ E, 1 < e.2) : 1 ≤ exp (bill J S) * V L E := by
  have he : keep E (S \ S) = ∅ := by
    rw [sdiff_self]
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he',hv⟩ := mem_filter.mp he
    have h' := hu _ he'
    exact notMem_empty _ (hv (Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩))
  simpa only [he,V_empty hl.1] using restore h hl hs (U := S) (Subset.refl _)

end ReciprocalMass.Sieve
