module

public import PrimePairs

@[expose] public section
noncomputable section
namespace LambertThree
open Finset PrimePairs
open scoped Classical

/-- The list retains repeated prime factors. -/
def Rank (E : Set ℕ) : Prop := ∀ x ∈ E, 0 < x ∧ x.primeFactorsList.length ≤ 3

variable {E : Set ℕ} {d q r v : ℕ}

theorem Rank.card (hE : Rank E) {x : ℕ} (hx : x ∈ E) : x.primeFactors.card ≤ 3 := by
  rw [← Nat.toFinset_factors]
  exact (List.toFinset_card_le _).trans (hE x hx).2

def touch2 (E : Set ℕ) (d q : ℕ) := touch (touch E d) q
def touch3 (E : Set ℕ) (d q r : ℕ) := touch (touch2 E d q) r

theorem fixedThree (hE : Rank E)
    (hd : d ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hv : v ≠ 0)
    (hdq : d.Coprime q) (hdr : d.Coprime r) (hqr : q.Coprime r)
    (hdv : d.Coprime v) (hqv : q.Coprime v) (hrv : r.Coprime v) :
    count (touch3 E d q r) (r*(q*(d*v))) = count (touch3 E d q r) (r*(q*d)) := by
  rw [← Nat.mul_assoc q,← Nat.mul_assoc r]
  apply stable (mul_ne_zero hr (mul_ne_zero hq hd)) hv
  rintro x ⟨⟨⟨he,h1⟩,h2⟩,h3⟩ hx
  by_contra h4
  obtain ⟨p,hp,hpd⟩ := meet_prime hx h1
  obtain ⟨s,hs,hsq⟩ := meet_prime hx h2
  obtain ⟨t,ht,htr⟩ := meet_prime hx h3
  obtain ⟨u,hu,huv⟩ := meet_prime hx h4
  have hps := separate_prime hdq hp hpd hsq
  have hpt := separate_prime hdr hp hpd htr
  have hpu := separate_prime hdv hp hpd huv
  have hst := separate_prime hqr hs hsq htr
  have hsu := separate_prime hqv hs hsq huv
  have htu := separate_prime hrv ht htr huv
  have hsub : ({p,s,t,u} : Finset ℕ) ⊆ x.primeFactors := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hl := (card_le_card hsub).trans (hE.card he)
  simp [hps,hpt,hst,hpu,hsu,htu] at hl

theorem threeDivisions (hE : Rank E)
    (hd : d ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hv : v ≠ 0)
    (hdq : d.Coprime q) (hdr : d.Coprime r) (hqr : q.Coprime r)
    (hdv : d.Coprime v) (hqv : q.Coprime v) (hrv : r.Coprime v) :
    count E v + count (touch E d) (q*(d*v)) + count (touch3 E d q r) (r*(q*d)) =
      count E (d*v) + count (touch2 E d q) (r*(q*(d*v))) := by
  have h₁ := PrimePairs.split E hd hv hdv
  have h₂ := PrimePairs.split (touch E d) hq (mul_ne_zero hd hv) (hdq.symm.mul_right hqv)
  have h₃ := PrimePairs.split (touch2 E d q) hr (mul_ne_zero hq (mul_ne_zero hd hv))
    (hqr.symm.mul_right (hdr.symm.mul_right hrv))
  rw [← fixedThree hE hd hq hr hv hdq hdr hqr hdv hqv hrv]
  unfold touch3 touch2 at *
  omega

end LambertThree
