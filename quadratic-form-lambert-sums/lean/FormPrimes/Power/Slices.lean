module

public import FormPrimes.Power.Marker

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open DirichletCharacter

namespace Draws
variable {P : Finset ℕ} {n Q k h : ℕ} [NeZero Q]

def slice (P : Finset ℕ) (k Q h : ℕ) :=
  (univ : Finset (Draws P k)).filter (fun v => h ≡ result v [MOD Q])

def amplitude (P : Finset ℕ) (χ : DC n) :=
  ‖∑ p ∈ P, χ p‖ / P.card

theorem apply_power (P : Finset ℕ) (k : ℕ) (χ : DC n) :
    ∑ v : Draws P k, χ (result v) = (∑ p ∈ P, χ p)^k := by
  rw [← sum_attach P (fun p => χ p)]
  change _ = (∑ p : P, χ p)^k
  rw [Fintype.sum_pow]
  exact sum_congr rfl fun v _ => by simp [result,Nat.cast_prod,map_prod]

theorem amp_reduce [NeZero n] (χ : DC n) (hp : ∀ p ∈ P, Nat.Coprime p n) :
    amplitude P χ = bias P (Tone.reduce χ) := by
  unfold amplitude bias
  congr 2
  refine sum_congr rfl fun p h => ?_
  have he := Tone.apply_extend (Tone.reduce χ).χ (conductor_dvd_level χ) (hp p h)
  change (Tone.reduce χ).lift (conductor_dvd_level χ) p = _ at he
  rwa [Tone.recover] at he

theorem inversion (P : Finset ℕ) (k : ℕ) (hh : h.Coprime Q) (g : ℕ → ℂ) :
    (Q.totient:ℂ) * ∑ v ∈ slice P k Q h, g (result v) =
      ∑ ψ : DC Q, ψ (h:ZMod Q)⁻¹ * ∑ v : Draws P k, g (result v) * ψ (result v) := by
  simp only [mul_sum]
  rw [sum_comm,slice,sum_filter]
  refine sum_congr rfl fun v _ => ?_
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hh
  have he := sum_char_inv_mul_char_eq ℂ hu (result v)
  simp only [ZMod.natCast_eq_natCast_iff] at he
  simp_rw [mul_left_comm _ (g _)]
  rw [← mul_sum,he]
  split <;> simp [mul_comm]

theorem twist (P : Finset ℕ) (k : ℕ) (hh : h.Coprime Q) (χ : DC n) :
    Q.totient * ‖∑ v ∈ slice P k Q h, χ (result v)‖ ≤
      (∑ ψ : DC Q, amplitude P (Tone.tensor χ ψ)^k) * (P.card:ℝ)^k := by
  have hi := inversion P k hh (fun p => χ p)
  rw [← Complex.norm_natCast,← norm_mul,hi,sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun ψ _ => ?_)
  rw [norm_mul]
  simp_rw [← Tone.apply_pair χ ψ]
  change _ * ‖∑ v : Draws P k, (Tone.tensor χ ψ) (result v)‖ ≤ _
  rw [apply_power,norm_pow,← mul_pow]
  refine (mul_le_of_le_one_left (by positivity) (norm_le_one _ _)).trans ?_
  by_cases hp : P.Nonempty
  · rw [amplitude,div_mul_cancel₀ _ (by exact_mod_cast (card_pos.mpr hp).ne')]
  simp [not_nonempty_iff_eq_empty.mp hp,amplitude]

end Draws

end PowerClasses
