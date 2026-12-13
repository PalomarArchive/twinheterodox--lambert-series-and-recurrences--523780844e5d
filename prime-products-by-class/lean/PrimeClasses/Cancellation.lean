module

public import PrimeClasses.Dominant

@[expose] public section
noncomputable section
namespace PrimeClasses
open Finset
variable {ι : Type} [Fintype ι]

open PrimePowersLambert

open PrimeProducts (Node)
variable (C : ι → Set ℕ)

def block (b : ℕ) (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (S : Finset Node)
    (m : Node → ℕ) (k : ℕ) : ℝ := ∑ t ∈ S, (t.2.2:ℝ) * term C b I z (m t) k

theorem cancel (b : ℕ) (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (S : Finset Node)
    (m : Node → ℕ) (k : ℕ) (h : balanced (k+1) S)
    (he : ∀ i ∈ S, ∀ j ∈ S, projection (k+1) i = projection (k+1) j →
      counts C (m i+(k+1)) = counts C (m j+(k+1))) :
    block C b I z S m k = 0 := by
  classical
  let f := fun x : ℤ => if hx : ∃ t ∈ S, projection (k+1) t = x then
    term C b I z (m hx.choose) k else 0
  refine Eq.trans ?_ (h f)
  apply sum_congr rfl
  intro t ht
  have hp : ∃ i ∈ S, projection (k+1) i = projection (k+1) t := ⟨t,ht,rfl⟩
  dsimp only [f]
  rw [dite_eq_left hp,term,term,he _ hp.choose_spec.1 t ht hp.choose_spec.2]

variable {C}

theorem surviving (sep : separated C) (b : ℕ) (I : Finset (ι → ℕ)) (z : (ι → ℕ) → ℤ) (S : Finset Node)
    (m : Node → ℕ) (K : ℕ) (hb : 2 ≤ b)
    (hi : ∀ n, ∃ w : ℤ, series C b I z n = w)
    (hc : ∀ k < K, block C b I z S m k = 0) :
    ∃ w : ℤ, HasSum (fun k => block C b I z S m (k+K)) (w:ℝ) := by
  choose v hv using hi
  have h : HasSum (block C b I z S m) ((∑ t ∈ S, t.2.2 * v (m t) : ℤ):ℝ) := by
    push_cast
    have ht : ∀ t ∈ S, HasSum (fun k => (t.2.2:ℝ)*term C b I z (m t) k)
        ((t.2.2:ℝ)*v (m t)) := by
      intro t _
      rw [← hv]
      exact (summable_tail sep _ _ _ hb _).hasSum.mul_left _
    exact hasSum_sum ht
  refine ⟨∑ t ∈ S, t.2.2 * v (m t),?_⟩
  have hvv := h.summable.sum_add_tsum_nat_add K
  rw [sum_eq_zero (fun i hi' => hc i (mem_range.mp hi')),zero_add,h.tsum_eq] at hvv
  exact hvv ▸ ((summable_nat_add_iff K).mpr h.summable).hasSum

end PrimeClasses
