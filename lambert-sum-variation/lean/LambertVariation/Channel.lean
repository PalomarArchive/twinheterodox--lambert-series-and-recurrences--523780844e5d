module

public import LambertVariation.Truncate

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve
open scoped Classical BigOperators

variable {I J : Type} [Fintype I] {S T : Finset ℕ} {s t : Finset J}
  {u : J → ℕ → Test I} {p : ℕ}

structure Channel (u : J → ℕ → Test I) (s : Finset J) (S : Finset ℕ) : Prop where
  fit : Fit plain S
  unit : ∀ i ∈ s, ∀ p ∈ S, small (u i p)
  period : ∀ i ∈ s, ∀ p ∈ S, repeats p (u i p)
  first : ∀ i ∈ s, ∀ p ∈ S, mean p (u i p) = density p
  pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p ∈ S, mean p (u i p * u j p) ≤ density p ^ 2

theorem Channel.sub (h : Channel u s S) (ht : T ⊆ S) : Channel u s T :=
  ⟨h.fit.sub ht, fun i hi p hp => h.unit i hi p (ht hp),
    fun i hi p hp => h.period i hi p (ht hp),fun i hi p hp => h.first i hi p (ht hp),
    fun i hi j hj he p hp => h.pair i hi j hj he p (ht hp)⟩

theorem Channel.pay (h : Channel u s S) {i : J} (hi : i ∈ s) (hp : p ∈ S) :
    Charge (modulus S) (u i p) p :=
  .atom (h.fit.primes _ hp).pos (dvd_prod_of_mem id hp) (h.unit _ hi _ hp) (h.period _ hi _ hp)

omit [Fintype I] in
theorem eval_prod (t : Finset J) (f : J → Test I) (x : I → ℕ) :
    (∏ i ∈ t, f i) x = ∏ i ∈ t, f i x := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [prod_insert hi,Pi.mul_apply,ih,prod_insert hi]

theorem Channel.product (h : Channel u s S) (ht : t ⊆ s) (hp : p ∈ S) :
    small (∏ i ∈ t, u i p) ∧ repeats p (∏ i ∈ t, u i p) := by
  constructor
  · intro x
    rw [eval_prod]
    have hn : ∀ i ∈ t, 0 ≤ u i p x := fun i hi => (h.unit i (ht hi) p hp x).1
    exact ⟨prod_nonneg hn,prod_le_one₀ hn fun i hi => (h.unit i (ht hi) p hp x).2⟩
  · intro x y hxy
    rw [eval_prod,eval_prod]
    exact prod_congr rfl fun i hi => h.period i (ht hi) p hp x y hxy

theorem Channel.antitone (h : Channel u s S) (ht : t ⊆ s) (hp : p ∈ S) {r : Finset J}
    (hr : r ⊆ t) : mean p (∏ i ∈ t, u i p) ≤ mean p (∏ i ∈ r, u i p) := by
  apply mean_mono
  intro x
  rw [eval_prod,eval_prod]
  have hn : ∀ i ∈ t, 0 ≤ u i p x := fun i hi => (h.unit i (ht hi) p hp x).1
  rw [← prod_sdiff hr]
  exact mul_le_of_le_one_left (prod_nonneg fun i hi => hn i (hr hi))
    (prod_le_one₀ (fun i hi => hn i (mem_sdiff.mp hi).1) fun i hi =>
      (h.unit i (ht (mem_sdiff.mp hi).1) p hp x).2)

theorem Channel.local_error (h : Channel u s S) (ht : t ⊆ s) (hp : p ∈ S) :
    |mean p (∏ i ∈ t, u i p) - density p ^ t.card| ≤ density p ^ 2 ∧
    |mean p (∏ i ∈ t, u i p)| ≤ mark (t = ∅) + density p := by
  have hp' := (h.fit.primes p hp).pos
  have hn := ((h.product ht hp).1.mean_bounds hp').1
  have h0 : 0 ≤ density p := by unfold density; positivity
  rw [abs_of_nonneg hn]
  rcases t.eq_empty_or_nonempty with he|⟨i,hi⟩
  · subst t
    simp only [prod_empty,mean_one I hp',card_empty,pow_zero,sub_self,abs_zero,mark,ite_true]
    exact ⟨sq_nonneg _,le_add_of_nonneg_right h0⟩
  constructor
  · by_cases he : t = {i}
    · rw [he,prod_singleton,h.first i (ht hi) p hp,card_singleton,pow_one,sub_self,abs_zero]
      exact sq_nonneg _
    obtain ⟨j,hj,hji⟩ : ∃ j ∈ t, j ≠ i := by
      by_contra! hh
      exact he (Subset.antisymm (fun j hj => mem_singleton.mpr (hh j hj)) (singleton_subset_iff.mpr hi))
    have hs : ({j,i} : Finset J) ⊆ t := insert_subset hj (singleton_subset_iff.mpr hi)
    have ha := h.antitone ht hp hs
    rw [prod_pair hji] at ha
    have hh := ha.trans (h.pair j (ht hj) i (ht hi) hji p hp)
    have hc : 2 ≤ t.card := by simpa [hji] using card_le_card hs
    have hd : density p ^ t.card ≤ density p ^ 2 :=
      pow_le_pow_of_le_one h0 ((one_div_le_one_div_of_le (by norm_num) (show (1:ℝ) ≤ p by
        exact_mod_cast hp')).trans (by norm_num)) hc
    rw [abs_le]
    constructor <;> linarith [pow_nonneg h0 t.card]
  · have he := h.antitone ht hp (singleton_subset_iff.mpr hi)
    rw [prod_singleton,h.first i (ht hi) p hp] at he
    exact he.trans (le_add_of_nonneg_left (mark_nn _))

omit [Fintype I] in
theorem coprime_mod (h : Fit plain S) (g : Fit plain T) (hd : Disjoint S T) :
    (modulus S).Coprime (modulus T) := by
  rw [modulus,Nat.coprime_prod_left_iff]
  intro p hp
  rw [modulus,Nat.coprime_prod_right_iff]
  intro q hq
  exact (Nat.coprime_primes (h.primes p hp) (g.primes q hq)).mpr
    (by rintro rfl;exact disjoint_left.mp hd hp hq)

end LambertVariation.Mesh
