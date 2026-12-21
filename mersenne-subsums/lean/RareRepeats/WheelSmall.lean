module

public import RareRepeats.WheelGcd

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Mesh
variable {P : Finset ℕ} {H Y a p j : ℕ}

theorem Align.small (h : Align H P Y) (hj : j ∈ Icc 1 H) (ha : a ∣ Y+j)
    (hw : ∀ p, Nat.Prime p → p ∣ a → p ∣ wheel H P) :
    a ∣ j ∨ (j = 4 ∧ ∃ p ∈ P, p ∣ a) := by
  obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
  by_cases hd : ∃ p ∈ P, p ∣ a
  · obtain ⟨p,hp,hd⟩ := hd
    have h4 := h.factor hp
    have h1 := h.large p hp
    have h2 := h.high
    have he := (Nat.modEq_zero_iff_dvd.mpr (hd.trans ha)).trans
      (Nat.modEq_zero_iff_dvd.mpr h4).symm
    exact Or.inr ⟨(he.add_left_cancel' Y).eq_of_lt_of_lt (by omega) (by omega),p,hp,hd⟩
  left
  have hjF : j ∣ F H := Nat.dvd_factorial hj1 (by omega)
  have hjY := hjF.trans ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h.low)
  obtain ⟨b,hb⟩ := dvd_add hjY (dvd_refl j)
  rw [hb] at ha
  refine Nat.Coprime.dvd_of_dvd_mul_right ?_ ha
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  have hpF : p ∣ F H := by
    rcases hp.dvd_mul.mp (hw p hp hpa) with d|d
    · exact hp.dvd_of_dvd_pow d
    exact False.elim (hd ⟨p,h.unroll hp (hp.dvd_of_dvd_pow d),hpa⟩)
  have hdY : j*p ∣ Y := (Nat.mul_dvd_mul hjF hpF).trans (by rw [← sq]; exact h.low)
  have hb' : j*p ∣ Y+j := hb.symm ▸ Nat.mul_dvd_mul_left j hpb
  have hl := Nat.le_of_dvd hj1 ((Nat.dvd_add_right hdY).mp hb')
  nlinarith [hp.two_le]

end Mesh
end RareRepeats
