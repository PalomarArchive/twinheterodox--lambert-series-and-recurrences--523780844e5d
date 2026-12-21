module

public import FormPrimes.Power.Summed

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

variable {ι : Type} {P : Finset ℕ} {k M Q K h : ℕ} {Z ρ η C B : ℝ}

/-- Distribution on a finite list with a common majorant indexed by
the primitive character, uniform over all its allowed lifts. -/
structure Law (T : Finset ι) (y : ι → ℕ) (Q : ℕ) (F B : ℝ) where
  nonempty : T.Nonempty
  bound : Tone → ℝ
  nn : ∀ x, 0 ≤ bound x
  total : ∀ I : Finset Tone, (∀ x ∈ I, x.level.Coprime Q ∧ (x.level:ℝ) ≤ F) →
    ∑ x ∈ I, bound x / (x.level:ℝ)^(1/4:ℝ) ≤ B
  eval : ∀ n : ℕ, [NeZero n] → n.Coprime Q → (n:ℝ) ≤ F →
    ∀ χ : DC n, ‖∑ v ∈ T, χ (y v)‖ ≤ bound (Tone.reduce χ) * T.card

namespace Smooth
variable [NeZero Q] (u : Smooth P Q Z ρ η k M)

include u

theorem populated (hh : h.Coprime Q) :
    (Draws.slice P k Q h).Nonempty := by
  have h1 := Draws.slice_size u.marker u.orthogonal hh u.rho u.uniform
  have hp := card_pos.mpr u.positive
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero] at h1
  exact h1.not_gt (by positivity)

def law (H : LargeSieve C) (hc : 1 ≤ C)
    (hcost : 2*C*(2*Z*(4*M)/P.card)^4 ≤ fourth Z / 2)
    (hw : 2 ≤ fourth Z)
    (hsmall : ∀ A : Finset Tone, (∀ x ∈ A, x.level.Coprime Q ∧ (x.level:ℝ) ≤ lowLimit Z) →
      ∑ x ∈ A, envelope P Q k η x ≤ B)
    (hh : h.Coprime Q) (hK : Z^M*Q ≤ Z^K) (he : 2*k*((K:ℝ)/P.card) ≤ η) :
    Law (Draws.slice P k Q h) Draws.result Q (Z^M) (B+24) where
  nonempty := u.populated hh
  bound := envelope P Q k η
  nn := envelope_nn _ _ _ u.eta
  total := fun _ => u.summed H hc hcost hw hsmall
  eval := fun _ _ ht hu χ => Draws.conditional u.marker u.primes u.hz ht u.orthogonal hh
    u.rho u.uniform ((mul_le_mul_of_nonneg_right hu (by positivity)).trans hK) he χ

theorem first_shell (H : LargeSieve C) (hc : 1 ≤ C)
    (hcost : 2*C*(2*Z*(4*M)/P.card)^4 ≤ fourth Z / 2)
    (I : Finset Tone) (hI : ∀ x ∈ I, x.level.Coprime Q ∧ (x.level:ℝ) ≤ lowLimit Z) :
    ∑ x ∈ I, envelope P Q k η x ≤ 4 * (fourth Z / 2 + 2) := by
  obtain ⟨hl,hs⟩ := low_square u.hz
  have hz : lowLimit Z ≤ Z^1 := by rw [pow_one]; nlinarith
  simpa only [pow_one] using u.shell H hc hcost (I:=I) (mem_Icc.mpr ⟨le_rfl,u.mp⟩)
    (fun x h => ⟨(hI x h).1,(hI x h).2.trans hz⟩)

end Smooth

end PowerClasses
