module

public import FormPrimes.Power.Smooth

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open Real

def fourth (Z : ℝ) := lowLimit Z ^ (1/4:ℝ)

namespace Smooth

variable {P : Finset ℕ} {k M Q j : ℕ} [NeZero Q] {Z ρ η C B : ℝ} {I : Finset Tone}
  (u : Smooth P Q Z ρ η k M) (H : LargeSieve C) (hc : 1 ≤ C)
  (hcost : 2*C*(2*Z*(4*M)/P.card)^4 ≤ fourth Z / 2)

include u H hc hcost

theorem shell (hj : j ∈ Icc 1 M)
    (hI : ∀ x ∈ I, x.level.Coprime Q ∧ (x.level:ℝ) ≤ Z^j) :
    ∑ x ∈ I, envelope P Q k η x ≤ 4 * ((fourth Z / 2)^j + 2) := by
  obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
  have hz := u.hz
  have hz' := zero_lt_one.trans hz
  have hc' := zero_lt_one.trans_le hc
  have hk := u.draws
  have hF := one_le_pow₀ (n:=j) hz.le
  refine u.count hF (pow_le_pow_right₀ hz.le hj2) (le_self_pow₀ hF (by decide : (2:ℕ) ≠ 0))
    (Or.inl le_rfl) hI (fun A ha => ?_)
  have he : ((Z^j)^2)^2 ≤ (2*Z)^(4*j) := by
    rw [← pow_mul,← pow_mul,show j*(2*2) = 4*j by ring]
    exact pow_le_pow_left₀ hz'.le (by linarith) _
  have ht := H.moment hc'.le u.positive u.primes hz (one_le_pow₀ hF) ha he
    (show 2*(4*j) ≤ k by omega)
  have hd : 2*Z*↑(4*j:ℕ)/P.card ≤ 2*Z*(4*M)/P.card := by
    push_cast
    gcongr
  have hb := pow_le_pow_left₀ (by positivity) hcost j
  rw [mul_pow,← pow_mul] at hb
  exact ht.trans (le_trans (mul_le_mul (le_self_pow₀ (by linarith : 1 ≤ 2*C) (by omega : j ≠ 0))
    (pow_le_pow_left₀ (by positivity) hd (4*j)) (by positivity) (by positivity)) hb)

theorem band (hj : j ∈ Icc 1 M) (hw : 2 ≤ fourth Z)
    (hI : ∀ x ∈ I, x.level.Coprime Q ∧ (x.level:ℝ) ≤ Z^j ∧
      lowLimit Z ^ j ≤ (x.level:ℝ)) :
    ∑ x ∈ I, envelope P Q k η x / (x.level:ℝ)^(1/4:ℝ) ≤ 12 * (1/2:ℝ)^j := by
  have hs := u.shell H hc hcost hj (I:=I) (fun x h => ⟨(hI x h).1,(hI x h).2.1⟩)
  have hw' : 0 < fourth Z := by linarith
  calc
    _ ≤ ∑ x ∈ I, envelope P Q k η x / fourth Z ^ j := by
      refine sum_le_sum fun x h => div_le_div_of_nonneg_left (envelope_nn _ _ _ u.eta _)
        (pow_pos hw' _) ?_
      have hl : 0 ≤ lowLimit Z := (exp_pos _).le
      unfold fourth
      rw [← rpow_mul_natCast hl,mul_comm (1/4:ℝ),rpow_natCast_mul hl]
      exact rpow_le_rpow (pow_nonneg hl j) (hI x h).2.2 (by norm_num)
    _ ≤ _ := by
      rw [← sum_div,div_le_iff₀ (pow_pos hw' _),mul_assoc,← mul_pow,one_div,inv_mul_eq_div]
      linarith [one_le_pow₀ (n:=j) (show 1 ≤ fourth Z / 2 by linarith)]

end Smooth

end PowerClasses
