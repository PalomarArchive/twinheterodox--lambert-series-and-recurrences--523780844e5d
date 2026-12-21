module

public import FormPrimes.Power.SliceSize

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

variable {P P' : Finset ℕ} {n k K Q : ℕ} {Z ρ L η : ℝ}

theorem Marker.thin (hm : Marker P Q L ρ) (hr : ρ ≤ 1)
    (hp : P' ⊆ P) (hp' : P'.Nonempty)
    (he : 2*((P \ P').card:ℝ) ≤ (η-ρ) * P'.card) : Marker P' Q L η := by
  intro x d hd hdq hdf hu
  have hP := card_pos.mpr (hp'.mono hp)
  have hP' := card_pos.mpr hp'
  have hb := hm x d hd hdq hdf hu
  rw [bias,div_le_iff₀ (by positivity)] at hb ⊢
  have hh : ‖∑ p ∈ P \ P', x.atNat p‖ ≤ ((P \ P').card:ℝ) := by
    refine (norm_sum_le ..).trans ((sum_le_sum fun p _ =>
      show ‖x.atNat p‖ ≤ 1 from DirichletCharacter.norm_le_one _ _).trans ?_)
    simp
  have heq := norm_sub_le (∑ p ∈ P, x.atNat p) (∑ p ∈ P \ P', x.atNat p)
  rw [show (∑ p ∈ P, x.atNat p) - ∑ p ∈ P \ P', x.atNat p = ∑ p ∈ P', x.atNat p from
    sub_eq_of_eq_add (by rw [add_comm,sum_sdiff hp])] at heq
  have ht : (P.card:ℝ) = ((P \ P').card:ℝ) + P'.card := by
    exact_mod_cast (card_sdiff_add_card_eq_card hp).symm
  rw [ht] at hb
  nlinarith [mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) (P \ P').card) hr]

theorem power_robust {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (h : a ≤ b + c) (hr : 2*k*c ≤ ρ) :
    a^k ≤ 2*(b^k + ρ^k) := by
  have hr' := le_trans (by positivity : 0 ≤ 2*k*c) hr
  by_cases he : a ≤ ρ
  · linarith [pow_le_pow_left₀ ha he k, pow_nonneg hb k, pow_nonneg hr' k]
  by_cases h' : a ≤ b
  · linarith [pow_le_pow_left₀ ha h' k, pow_nonneg hb k, pow_nonneg hr' k]
  have haux (l : ℕ) : a^l*a ≤ b^l*a + l*c*a^l := by
    induction l with
    | zero => simp
    | succ l ih =>
      have ht := mul_le_mul_of_nonneg_right h (mul_nonneg (pow_nonneg hb l) ha)
      have hx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb (le_of_not_ge h') l)
        (mul_nonneg hc ha)
      rw [pow_succ,pow_succ,Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_right ih ha]
  have hp : 0 < a := hr'.trans_lt (lt_of_not_ge he)
  refine le_of_mul_le_mul_right ?_ hp
  have ht := mul_le_mul_of_nonneg_right (hr.trans (le_of_not_ge he)) (pow_nonneg ha k)
  linarith [haux k,mul_nonneg (pow_nonneg hr' k) ha]

namespace Draws
open DirichletCharacter

theorem amp_change [NeZero n] (χ : DC n) (hp : P ⊆ window Z)
    (hz : 1 < Z) (hn : (n:ℝ) ≤ Z^K) :
    amplitude P χ ≤ bias P (Tone.reduce χ) + K / (P.card:ℝ) := by
  let x := Tone.reduce χ
  let g (p : ℕ) := χ p - x.atNat p
  let T := P.filter fun p => p ∣ n
  have hh : ∑ p ∈ P, g p = ∑ p ∈ T, g p := by
    refine (sum_subset (filter_subset ..) ?_).symm
    intro p h ht
    have hpn := (inWindow (hp h)).1.coprime_iff_not_dvd.mpr
      (fun he => ht (mem_filter.mpr ⟨h,he⟩))
    have hu := Tone.apply_extend x.χ (conductor_dvd_level χ) hpn
    change x.lift (conductor_dvd_level χ) p = x.atNat p at hu
    rw [show x.lift (conductor_dvd_level χ) = χ from Tone.recover χ] at hu
    exact sub_eq_zero.mpr hu
  have ht : ‖∑ p ∈ T, g p‖ ≤ K := by
    have hx (p) (h : p ∈ T) : ‖g p‖ ≤ 1 := by
      have hv := (inWindow (hp (mem_filter.mp h).1)).1
      have h' := mt (ZMod.isUnit_iff_coprime p n).mp
        (fun he => (hv.coprime_iff_not_dvd.mp he) (mem_filter.mp h).2)
      unfold g; rw [χ.map_nonunit h',zero_sub,norm_neg]
      exact norm_le_one _ _
    refine (norm_sum_le ..).trans ((sum_le_sum hx).trans ?_)
    simpa using (show (T.card:ℝ) ≤ K by exact_mod_cast budget_prime hp hz (NeZero.pos n) hn)
  rw [← hh] at ht
  unfold g at ht
  rw [sum_sub_distrib] at ht
  rw [amplitude,bias,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact (norm_le_norm_sub_add _ _).trans (by rw [add_comm]; exact add_le_add le_rfl ht)

theorem robust [NeZero n] (χ : DC n) (hp : P ⊆ window Z)
    (hz : 1 < Z) (hn : (n:ℝ) ≤ Z^K) (hr : 2*k*((K:ℝ)/P.card) ≤ ρ) :
    amplitude P χ ^ k ≤ 2 * (bias P (Tone.reduce χ)^k + ρ^k) :=
  power_robust (by unfold amplitude; positivity) (bias_nn _ _) (by positivity)
    (amp_change χ hp hz hn) hr

end Draws

end PowerClasses
