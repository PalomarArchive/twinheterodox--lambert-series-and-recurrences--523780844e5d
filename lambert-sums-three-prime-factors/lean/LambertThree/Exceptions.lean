module

public import LambertThree.Infinite

@[expose] public section
noncomputable section
namespace LambertThree
open PrimePairs
open scoped Classical

/-- Theorem 1. Remove the finite set of exceptional exponents. -/
theorem main {E : Set ℕ} (hi : E.Infinite) (hp : ∀ n ∈ E, 0 < n)
    (he : {n ∈ E | 4 ≤ n.primeFactorsList.length}.Finite) {b : ℕ} (hb : 2 ≤ b) :
    Irrational (lambert b E) := by
  let D := {n ∈ E | 4 ≤ n.primeFactorsList.length}
  let F := E \ D
  have hF : Rank F := by
    intro n hn
    exact ⟨hp n hn.1, Nat.le_of_lt_succ (lt_of_not_ge fun h => hn.2 ⟨hn.1,h⟩)⟩
  have hf : F.Infinite := hi.sdiff he
  have hd : (symmDiff E F).Finite := by
    apply he.subset
    intro n hn
    simp only [Set.mem_symmDiff,F,Set.mem_sdiff,D,Set.mem_ofPred_eq] at hn
    change n ∈ E ∧ 4 ≤ n.primeFactorsList.length
    tauto
  have hs : Summable ((symmDiff E F).indicator (fun j => (1:ℝ)/j)) := by
    apply summable_of_ne_finset_zero (s:=hd.toFinset)
    intro j hj
    exact Set.indicator_of_notMem (by simpa using hj) _
  obtain ⟨r,hr⟩ := (SparseLambert.difference b E F hb hs).mpr hd
  have hu : lambert b E - lambert b F = (r:ℝ) := by
    have eqn (A : Set ℕ) : SparseLambert.subseries b A = lambert b A := by
      simp only [SparseLambert.subseries,Set.indicator,lambert]
    rwa [eqn,eqn] at hr
  rintro ⟨q,hq⟩
  apply bounded hF hf hb
  exact ⟨q-r,by rw [Rat.cast_sub,hq,← hu,sub_sub_cancel]⟩

/-- Corollary 1. A rational sum at base two forces infinitely many exceptions. -/
theorem counter {E : Set ℕ} (hi : E.Infinite) (hp : ∀ n ∈ E, 0 < n)
    (hq : ∃ q : ℚ, lambert 2 E = (q:ℝ)) :
    {n ∈ E | 4 ≤ n.primeFactorsList.length}.Infinite := by
  obtain ⟨q,hq⟩ := hq
  exact fun he => main hi hp he (by decide : 2 ≤ (2:ℕ)) ⟨q,hq.symm⟩

/-- Includes sets consisting entirely of semiprimes or entirely of triple products. -/
theorem fixedLength {E : Set ℕ} (hi : E.Infinite) (hp : ∀ n ∈ E, 0 < n)
    {k : ℕ} (hk : k ≤ 3) (hl : ∀ n ∈ E, n.primeFactorsList.length = k)
    {b : ℕ} (hb : 2 ≤ b) : Irrational (lambert b E) :=
  bounded (fun n hn => ⟨hp n hn,(hl n hn).le.trans hk⟩) hi hb

end LambertThree
