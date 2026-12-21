module

public import FormPrimes.PrimeDensity

@[expose] public section
noncomputable section
namespace FormPrimes
open Finset
open scoped Classical

open Filter Topology

variable {G : Type} [Group G] [Fintype G] {Q : Finset ℕ}
  {U I : ℕ → Subgroup G} {fr : ℕ → G}

def Odds (Q : Finset ℕ) := ∀ q ∈ Q, Nat.Prime q ∧ 2 < q

/-- Prime-counting Chebotarev over the rationals, expressed relative to the
    prime counting function. Values at ramified primes can be arbitrary. -/
def ChebClasses (fr : ℕ → G) :=
  ∀ D : G → Prop, (∀ x y, D x → D (y*x*y⁻¹)) →
    Tendsto (proportion (fun p => D (fr p))) atTop
      (𝓝 (((univ.filter D).card:ℝ) / Fintype.card G))

/-- U q is the kernel of restriction to the ring class field of discriminant
    -4q. I l is inertia at a chosen prime over l in the compositum. -/
def Ramification (Q : Finset ℕ) (U I : ℕ → Subgroup G) : Prop :=
  ∀ q ∈ Q, (U q).Normal ∧ ¬ I q ≤ U q ∧
    ∀ l : ℕ, Nat.Prime l → ¬ l ∣ 4*q → I l ≤ U q

def Cox (Q : Finset ℕ) (U : ℕ → Subgroup G) (fr : ℕ → G) :=
  ∀ q ∈ Q, ∀ᶠ p : ℕ in atTop, p.Prime → (represented q p = true ↔ fr p ∈ U q)

def disposition (Q T : Finset ℕ) (U : ℕ → Subgroup G) (x : G) :=
  ∀ q ∈ Q, x ∈ U q ↔ q ∈ T

omit [Fintype G] in
theorem Ramification.other (ho : Odds Q) (hr : Ramification Q U I) {q l : ℕ}
    (hq : q ∈ Q) (hl : l ∈ Q) (he : l ≠ q) : I l ≤ U q := by
  obtain ⟨hp,h2⟩ := ho l hl
  apply (hr q hq).2.2 l hp
  intro hd
  rcases hp.dvd_mul.mp hd with h|h
  · have he' : l ∣ 2 := hp.dvd_of_dvd_pow (show l ∣ 2^2 from h)
    exact not_le.mpr h2 (Nat.le_of_dvd (by decide) he')
  exact he ((Nat.prime_dvd_prime_iff_eq hp (ho q hq).1).mp h)

omit [Fintype G] in
theorem disposition_exists (ho : Odds Q) (hr : Ramification Q U I) (T : Finset ℕ) :
    ∃ x : G, disposition Q T U x := by
  suffices step : ∀ s : Finset ℕ, s ⊆ Q →
      ∃ x : G, ∀ q ∈ Q, x ∈ U q ↔ q ∉ s by
    obtain ⟨x,hx⟩ := step (Q \ T) sdiff_subset
    refine ⟨x,fun q hq => ?_⟩
    simpa [hq] using hx q hq
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨1,by simp⟩
  | @insert l s hl ih =>
    intro h
    obtain ⟨hlQ,hs⟩ := insert_subset_iff.mp h
    obtain ⟨x,hx⟩ := ih hs
    have ht := (hr l hlQ).2.1
    change ¬ ∀ ⦃y : G⦄, y ∈ I l → y ∈ U l at ht
    push Not at ht
    obtain ⟨y,hy,hh⟩ := ht
    refine ⟨x*y,?_⟩
    intro q hq
    by_cases he : q = l
    · subst q
      have hh' : x*y ∉ U l := by
        intro hy'
        exact hh (by simpa using (U l).mul_mem ((U l).inv_mem ((hx l hlQ).mpr hl)) hy')
      simp [hh']
    have hu := hr.other ho hq hlQ (Ne.symm he) hy
    rw [mem_insert,or_iff_right he,← hx q hq]
    exact ⟨fun hv => by simpa using (U q).mul_mem hv ((U q).inv_mem hu),
      fun hv => (U q).mul_mem hv hu⟩

theorem disposition_density (ho : Odds Q) (hr : Ramification Q U I)
    (hc : ChebClasses fr) (T : Finset ℕ) :
    PositiveDensity (fun p => disposition Q T U (fr p)) := by
  have h (x y : G) (hx : disposition Q T U x) : disposition Q T U (y*x*y⁻¹) := by
    intro q hq
    have hn := (hr q hq).1
    rw [← hx q hq]
    exact ⟨fun ht => by simpa [mul_assoc] using hn.conj_mem _ ht y⁻¹,
      fun ht => hn.conj_mem _ ht y⟩
  refine ⟨_,?_,hc _ h⟩
  have ht : 0 < (univ.filter (disposition Q T U)).card := by
    obtain ⟨x,hx⟩ := disposition_exists ho hr T
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have hn : 0 < Fintype.card G := Fintype.card_pos
  positivity
end FormPrimes
