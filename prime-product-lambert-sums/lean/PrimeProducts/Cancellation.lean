module

public import PrimeProducts.Reduction

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

open PrimePowersLambert

abbrev Node := ℕ × ℕ × ℤ

def block (b : ℕ) (I : Finset ℕ) (z : ℕ → ℤ) (S : Finset Node)
    (m : Node → ℕ) (k : ℕ) : ℝ := ∑ t ∈ S, (t.2.2:ℝ) * term b I z (m t) k

theorem cancel (b : ℕ) (I : Finset ℕ) (z : ℕ → ℤ) (S : Finset Node)
    (m : Node → ℕ) (k : ℕ) (h : balanced (k+1) S)
    (he : ∀ i ∈ S, ∀ j ∈ S, projection (k+1) i = projection (k+1) j →
      (m i+(k+1)).primeFactors.card = (m j+(k+1)).primeFactors.card) :
    block b I z S m k = 0 := by
  classical
  let f := fun x : ℤ => if hx : ∃ t ∈ S, projection (k+1) t = x then
    term b I z (m hx.choose) k else 0
  refine Eq.trans ?_ (h f)
  apply sum_congr rfl
  intro t ht
  have hp : ∃ i ∈ S, projection (k+1) i = projection (k+1) t := ⟨t,ht,rfl⟩
  dsimp only [f]
  rw [dite_eq_left hp,term,term,he _ hp.choose_spec.1 t ht hp.choose_spec.2]

theorem surviving (b : ℕ) (I : Finset ℕ) (z : ℕ → ℤ) (S : Finset Node)
    (m : Node → ℕ) (K : ℕ) (hb : 2 ≤ b)
    (hi : ∀ n, ∃ w : ℤ, series b I z n = w)
    (hc : ∀ k < K, block b I z S m k = 0) :
    ∃ w : ℤ, HasSum (fun k => block b I z S m (k+K)) (w:ℝ) := by
  choose v hv using hi
  have h : HasSum (block b I z S m) ((∑ t ∈ S, t.2.2 * v (m t) : ℤ):ℝ) := by
    push_cast
    have ht : ∀ t ∈ S, HasSum (fun k => (t.2.2:ℝ)*term b I z (m t) k)
        ((t.2.2:ℝ)*v (m t)) := by
      intro t _
      rw [← hv]
      exact (summable_tail _ _ _ hb _).hasSum.mul_left _
    exact hasSum_sum ht
  refine ⟨∑ t ∈ S, t.2.2 * v (m t),?_⟩
  have hvv := h.summable.sum_add_tsum_nat_add K
  rw [sum_eq_zero (fun i hi' => hc i (mem_range.mp hi')),zero_add,h.tsum_eq] at hvv
  exact hvv ▸ ((summable_nat_add_iff K).mpr h.summable).hasSum

end PrimeProducts
