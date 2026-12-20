module

public import ReciprocalMass.Obstruction
public import ReciprocalMass.Count

@[expose] public section
noncomputable section
namespace ReciprocalMass
open Finset Real Filter
open scoped Classical Topology

theorem pointwise {b : ℕ} (hb : 2 ≤ b) (a : ℕ → ℤ) (ha : Bounded a)
    (hu : Unbounded (support a)) (hq : ∃ q : ℚ, value b a = q) (k : ℕ) :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ᶠ x : ℝ in atTop, mass (support a) x ≤ T x^k →
      η*T x/log (T x) ≤ restricted (support a) K x := by
  obtain ⟨f,hf,hs,hw⟩ := whole_sequence hb ha hq
  rw [← hs] at hu ⊢
  exact Sieve.obstruct hb hf hu hw k

/-- Theorem 1. Every sufficiently large cutoff satisfies the mass bound. -/
theorem lower {b : ℕ} (hb : 2 ≤ b) (a : ℕ → ℤ) (ha : Bounded a)
    (hu : Unbounded (support a)) (hq : ∃ q : ℚ, value b a = q) :
    Lower (support a) := by
  obtain ⟨K,η,_,he,h⟩ := pointwise hb a ha hu hq 1
  refine ⟨η,he,?_⟩
  filter_upwards [h,large_T.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop η)),
    large_T.eventually (eventually_ge_atTop 1)] with x hx hl ht
  by_cases hs : mass (support a) x ≤ T x ^ 1
  · refine (hx hs).trans ?_
    unfold restricted
    exact mass_mono (fun _ hd => hd.1) le_rfl
  rw [pow_one] at hs
  refine le_trans ?_ (le_of_not_ge hs)
  rw [div_le_iff₀ (by linarith : 0 < log (T x)),mul_comm η]
  exact mul_le_mul_of_nonneg_left hl (by linarith)

/-- Polynomial-mass specialization of the localized conclusion. -/
theorem localized {b : ℕ} (hb : 2 ≤ b) (a : ℕ → ℤ) (ha : Bounded a)
    (hu : Unbounded (support a)) (hq : ∃ q : ℚ, value b a = q)
    (hp : Polynomial (support a)) : LocalLower (support a) := by
  obtain ⟨k,hk⟩ := hp
  obtain ⟨K,η,hK,he,h⟩ := pointwise hb a ha hu hq k
  exact ⟨K,η,hK,he,hk.mp h⟩

/-- The restricted lower bound, with a growing cutoff exceeding the permitted
small-prime product for all sufficiently large arguments. -/
theorem restricted_mass {b : ℕ} (hb : 2 ≤ b) (a : ℕ → ℤ) (ha : Bounded a)
    (hu : Unbounded (support a)) (hq : ∃ q : ℚ, value b a = q)
    (hp : Polynomial (support a)) :
    LocalLower (support a) ∧ Tendsto cutoff atTop atTop ∧
      ∀ C : ℝ, ∀ᶠ x : ℝ in atTop, C * log (T x)^3 < cutoff x :=
  ⟨localized hb a ha hu hq hp,cutoff_grows,cutoff_large⟩

/-- Dilation criterion on supports of lower normalized mass zero. -/
theorem dilation {b : ℕ} (hb : 2 ≤ b) (A : ℕ → Prop) [DecidablePred A]
    (hA : Thin A) (S : Finset ℕ) (hp : ∀ j ∈ S, 0 < j) (c : ℕ → ℚ) :
    (∃ q : ℚ, combination b A S c = q) ↔
      ∀ᶠ n : ℕ in atTop, grouped A S c n = 0 :=
  dilation_of_lower hb (lower hb) A hA S hp c

/-- If primes dividing the support are unbounded, every nonempty combination
with nonzero coefficients on its support is irrational. -/
theorem fresh_independent {b : ℕ} (hb : 2 ≤ b) (A : ℕ → Prop) (h0 : ¬ A 0)
    (hA : Thin A) (hp : NewPrimes A) (S : Finset ℕ) (hs : S.Nonempty)
    (c : ℕ → ℚ) (hc : ∀ j ∈ S, 0 < j ∧ c j ≠ 0) :
    Irrational (combination b A S c) := by
  rintro ⟨q,hq⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((dilation hb A hA S
    (fun j hj => (hc j hj).1) c).mp ⟨q,hq.symm⟩)
  obtain ⟨n,hn,he⟩ := fresh A h0 hp S hs c hc N
  exact he (hN n hn.le)

/-- Linear independence with 1, for every infinite subset of the composite example. -/
theorem block_independent {b : ℕ} (hb : 2 ≤ b) (A : ℕ → Prop)
    (hun : Unbounded A) (ha : ∀ d, A d → logBlocks d)
    (S : Finset ℕ) (hs : S.Nonempty) (c : ℕ → ℚ)
    (hc : ∀ j ∈ S, 0 < j ∧ c j ≠ 0) : Irrational (combination b A S c) :=
  independent_of_local hb (localized hb) A hun ha S hs c hc

end ReciprocalMass
