module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.PrimeFin

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

/-- Selected exponents dividing a positive argument. -/
def hits (E : Set ℕ) (n : ℕ) := n.divisors.filter (· ∈ E)

def count (E : Set ℕ) (n : ℕ) : ℕ := (hits E n).card

/-- Keep all exponents meeting the prime support of the denominator. -/
def touch (E : Set ℕ) (d : ℕ) : Set ℕ := {a ∈ E | ¬a.Coprime d}

variable {E : Set ℕ} {a d q r v : ℕ}

theorem mem_hits {n : ℕ} (hn : n ≠ 0) : a ∈ hits E n ↔ a ∣ n ∧ a ∈ E := by
  simp [hits,Nat.mem_divisors,hn]

theorem split (E : Set ℕ) (hd : d ≠ 0) (hv : v ≠ 0) (h : d.Coprime v) :
    count E (d*v) = count E v + count (touch E d) (d*v) := by
  have h₁ : (hits E (d*v)).filter (fun x => x.Coprime d) = hits E v := by
    ext x
    rw [mem_filter,mem_hits (mul_ne_zero hd hv),mem_hits hv]
    exact ⟨fun ⟨⟨hx,he⟩,hc⟩ => ⟨hc.dvd_of_dvd_mul_left hx,he⟩,
      fun ⟨hx,he⟩ => ⟨⟨dvd_mul_of_dvd_right hx _,he⟩,Nat.Coprime.of_dvd_left hx h.symm⟩⟩
  have h₂ : (hits E (d*v)).filter (fun x => ¬x.Coprime d) = hits (touch E d) (d*v) := by
    ext x
    simp only [mem_filter,mem_hits (mul_ne_zero hd hv),touch,Set.mem_ofPred_eq,and_assoc]
  have hcard := card_filter_add_card_filter_not (s:=hits E (d*v)) (fun x => x.Coprime d)
  rw [h₁,h₂] at hcard
  exact hcard.symm

theorem meet_prime (ha : a ≠ 0) (h : ¬a.Coprime d) : ∃ p ∈ a.primeFactors, p ∣ d := by
  by_contra hn
  exact h (Nat.coprime_of_dvd' fun p hp hx hy =>
    (hn ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hx,ha⟩,hy⟩).elim)

theorem separate_prime {p s : ℕ} (h : d.Coprime q)
    (hp : p ∈ a.primeFactors) (hd : p ∣ d) (hq : s ∣ q) : p ≠ s := by
  rintro rfl
  exact (Nat.prime_of_mem_primeFactors hp).ne_one ((Nat.Coprime.of_dvd_left hd h).eq_one_of_dvd hq)

theorem stable (hd : d ≠ 0) (hv : v ≠ 0)
    (h : ∀ x ∈ E, x ≠ 0 → x.Coprime v) :
    count E (d*v) = count E d := by
  unfold count
  congr 1
  ext x
  rw [mem_hits (mul_ne_zero hd hv),mem_hits hd]
  exact ⟨fun ⟨hx,he⟩ => ⟨(h x he (ne_zero_of_dvd_ne_zero (mul_ne_zero hd hv) hx)).dvd_of_dvd_mul_right hx,he⟩,
    fun ⟨hx,he⟩ => ⟨dvd_mul_of_dvd_left hx v,he⟩⟩

/-- The last correction is fixed. Each of two coprime denominators uses
one distinct prime, leaving none for the varying argument. -/
theorem fixedTwo (hE : ∀ x ∈ E, x.primeFactors.card ≤ 2)
    (hd : d ≠ 0) (hq : q ≠ 0) (hv : v ≠ 0)
    (hdq : d.Coprime q) (hdv : d.Coprime v) (hqv : q.Coprime v) :
    count (touch (touch E d) q) (q*(d*v)) = count (touch (touch E d) q) (q*d) := by
  rw [← Nat.mul_assoc]
  apply stable (mul_ne_zero hq hd) hv
  rintro x ⟨⟨he,h1⟩,h2⟩ hx
  by_contra h3
  obtain ⟨p,hp,hpd⟩ := meet_prime hx h1
  obtain ⟨s,hs,hsq⟩ := meet_prime hx h2
  obtain ⟨t,ht,htv⟩ := meet_prime hx h3
  have hps := separate_prime hdq hp hpd hsq
  have hpt := separate_prime hdv hp hpd htv
  have hst := separate_prime hqv hs hsq htv
  have hsub : ({p,s,t} : Finset ℕ) ⊆ x.primeFactors := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hl := (card_le_card hsub).trans (hE x he)
  simp [hps,hpt,hst] at hl

/-- Two layers of division. The row denominators may be composite. -/
theorem twoDivisions (hE : ∀ x ∈ E, x.primeFactors.card ≤ 2)
    (hd : d ≠ 0) (hq : q ≠ 0) (hv : v ≠ 0)
    (hdq : d.Coprime q) (hdv : d.Coprime v) (hqv : q.Coprime v) :
    count E v + count (touch E d) (q*(d*v)) =
      count E (d*v) + count (touch (touch E d) q) (q*d) := by
  have h₁ := split E hd hv hdv
  have h₂ := split (touch E d) hq (mul_ne_zero hd hv) (hdq.symm.mul_right hqv)
  rw [fixedTwo hE hd hq hv hdq hdv hqv] at h₂
  omega

end PrimePairs
