module

public import FormPrimes.Power.Slices

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open DirichletCharacter

namespace Draws
variable {P : Finset ℕ} {k h Q : ℕ} [NeZero Q] {L ρ : ℝ}

theorem amp_marker (hm : Marker P Q L ρ) (hp : ∀ p ∈ P, Nat.Coprime p Q)
    {ψ : DC Q} (hψ : ψ ≠ 1) : amplitude P ψ ≤ ρ := by
  rw [amp_reduce ψ hp]
  let x := Tone.reduce ψ
  have ho : 1 < x.level := lt_of_le_of_ne x.pos
    (fun he => hψ (eq_one_iff_conductor_eq_one.mpr he.symm))
  have ht : (1:ℝ) ≤ x.level := by exact_mod_cast x.pos
  exact hm x x.level ho (conductor_dvd_level _) dvd_rfl (le_max_of_le_right (by nlinarith))

theorem slice_size (hm : Marker P Q L ρ) (hp : ∀ p ∈ P, Nat.Coprime p Q)
    (hh : h.Coprime Q) (hr : 0 ≤ ρ) (hk : Q * ρ^k ≤ 1/2) :
    (P.card:ℝ)^k ≤ 2 * (Q.totient:ℝ) * (slice P k Q h).card := by
  let f (ψ : DC Q) := ψ (h:ZMod Q)⁻¹ * (∑ p ∈ P, ψ p)^k
  let I := (univ : Finset (DC Q)).erase 1
  have hunit : IsUnit ((h:ZMod Q)⁻¹) := by
    have he := ZMod.coe_mul_inv_eq_one h hh
    exact ⟨⟨_,_,mul_comm _ _ |>.trans he,he⟩,rfl⟩
  have he : f 1 = (P.card:ℂ)^k := by
    have hone (p) (h : p ∈ P) : (1 : DC Q) p = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (hp p h))
    simp [f,MulChar.one_apply hunit,sum_congr (s₂:=P) rfl hone]
  have hv : (Q.totient:ℂ) * (slice P k Q h).card = f 1 + ∑ ψ ∈ I, f ψ := by
    rw [show f 1 + ∑ ψ ∈ I, f ψ = ∑ ψ, f ψ from add_sum_erase _ _ (mem_univ _)]
    simpa [f,apply_power] using inversion P k hh (fun _ => 1)
  have hb : ‖∑ ψ ∈ I, f ψ‖ ≤ (P.card:ℝ)^k / 2 := by
    refine (norm_sum_le ..).trans ?_
    have hi : I.card ≤ Q := (card_le_card (erase_subset _ _)).trans
      (by rw [card_univ]; exact char_count Q)
    have hx (ψ) (h : ψ ∈ I) : ‖f ψ‖ ≤ (ρ*P.card)^k := by
      unfold f
      rw [norm_mul,norm_pow]
      refine (mul_le_of_le_one_left (by positivity) (norm_le_one _ _)).trans ?_
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      by_cases hP : P.Nonempty
      · have ha := amp_marker hm hp (mem_erase.mp h).1
        exact (div_le_iff₀ (by exact_mod_cast card_pos.mpr hP : 0 < (P.card:ℝ))).mp ha
      simp [not_nonempty_iff_eq_empty.mp hP]
    refine (sum_le_sum hx).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_pow,← mul_assoc]
    have ht := (mul_le_mul_of_nonneg_right (show (I.card:ℝ) ≤ Q by exact_mod_cast hi)
      (pow_nonneg hr k)).trans hk
    linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ (P.card:ℝ)^k by positivity)]
  have ha := norm_sub_le ((Q.totient:ℂ) * (slice P k Q h).card) (∑ ψ ∈ I, f ψ)
  rw [show (Q.totient:ℂ) * (slice P k Q h).card - ∑ ψ ∈ I, f ψ = f 1 by
    rw [hv,add_sub_cancel_right],he,norm_pow,Complex.norm_natCast,norm_mul,
    Complex.norm_natCast,Complex.norm_natCast] at ha
  linarith

end Draws

end PowerClasses
