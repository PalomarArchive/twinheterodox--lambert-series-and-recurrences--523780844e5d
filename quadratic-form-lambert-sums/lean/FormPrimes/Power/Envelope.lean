module

public import FormPrimes.Power.Perturb

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

open DirichletCharacter

variable {P : Finset ℕ} {n k K Q h : ℕ} [NeZero Q] {Z L ρ η : ℝ}

/-- The primitive representative of a twist on the coprime part of a modulus. -/
def twistedTone (x : Tone) (ψ : DC Q) : Tone :=
  if hx : x.level.Coprime Q then
    x.join (Tone.reduce ψ) (hx.of_dvd_right (conductor_dvd_level ψ))
  else x

theorem twistedTone_level {x : Tone} (hx : x.level.Coprime Q) (ψ : DC Q) :
    (twistedTone x ψ).level = x.level * ψ.conductor := by
  rw [twistedTone,dite_eq_left hx]; rfl

theorem twistedTone_tensor [NeZero n] (χ : DC n) (ψ : DC Q) (hc : n.Coprime Q) :
    Tone.reduce (Tone.tensor χ ψ) = twistedTone (Tone.reduce χ) ψ := by
  have hx : (Tone.reduce χ).level.Coprime Q := hc.of_dvd_left (conductor_dvd_level χ)
  rw [twistedTone,dite_eq_left hx,Tone.tensor_reduce χ ψ hc]

theorem twistedTone_inj {x y : Tone} (hx : x.level.Coprime Q) (hy : y.level.Coprime Q)
    {ψ φ : DC Q} (h : twistedTone x ψ = twistedTone y φ) : x = y ∧ ψ = φ := by
  rw [twistedTone,dite_eq_left hx,twistedTone,dite_eq_left hy] at h
  have he := Tone.join_inj hx hy (conductor_dvd_level ψ) (conductor_dvd_level φ) h
  exact ⟨he.1,Tone.reduce_inj he.2⟩

def envelope (P : Finset ℕ) (Q : ℕ) [NeZero Q] (k : ℕ) (η : ℝ) (x : Tone) : ℝ :=
  4 * ∑ ψ : DC Q, (bias P (twistedTone x ψ)^k + η^k)

theorem envelope_nn (P : Finset ℕ) (Q : ℕ) [NeZero Q] (k : ℕ) (he : 0 ≤ η) (x : Tone) :
    0 ≤ envelope P Q k η x :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ =>
    add_nonneg (pow_nonneg (bias_nn ..) _) (pow_nonneg he _))

namespace Draws

theorem conditional [NeZero n] (hm : Marker P Q L ρ)
    (hp : P ⊆ window Z) (hz : 1 < Z) (hc : n.Coprime Q)
    (hu : ∀ p ∈ P, Nat.Coprime p Q) (hh : h.Coprime Q) (hr : 0 ≤ ρ) (hk : Q * ρ^k ≤ 1/2)
    (hn : (n:ℝ)*Q ≤ Z^K) (he : 2*k*((K:ℝ)/P.card) ≤ η) (χ : DC n) :
    ‖∑ v ∈ slice P k Q h, χ (result v)‖ ≤
      envelope P Q k η (Tone.reduce χ) * (slice P k Q h).card := by
  have ht := twist P k hh χ
  have ha := slice_size hm hu hh hr hk
  have hq : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos Q)
  apply le_of_mul_le_mul_left _ hq
  refine ht.trans ((mul_le_mul_of_nonneg_left ha
    (sum_nonneg fun _ _ => pow_nonneg (by unfold amplitude; positivity) _)).trans ?_)
  have hb (ψ : DC Q) (_ : ψ ∈ univ) := robust (Tone.tensor χ ψ) hp hz (K:=K)
    (by rwa [Nat.cast_mul]) he
  have hb' := sum_le_sum hb
  simp_rw [twistedTone_tensor _ _ hc] at hb'
  rw [← mul_sum] at hb'
  refine (mul_le_mul_of_nonneg_right hb' (by positivity)).trans ?_
  unfold envelope
  exact le_of_eq (by ring)

end Draws

end PowerClasses
