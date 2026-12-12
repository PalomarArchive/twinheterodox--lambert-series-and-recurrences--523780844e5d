module

public import PrimeProducts.Polynomial

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

theorem pairs_sub_prime (b : ℕ) (c : ℚ) (hb : 2 ≤ b) :
    Irrational (products b 2 - (c:ℝ)*products b 1) := by
  rintro ⟨r,hr⟩
  let q := fun j : ℕ => if j=2 then (1:ℚ) else -c
  have hh : (↑(-r):ℝ) + ∑ j ∈ ({1,2}:Finset ℕ), (q j:ℝ)*products b j = 0 := by
    simp [q,hr]
  have he := independent b {1,2} q (-r) hb (by simp) hh
  have := he.2 2 (by simp)
  simp [q] at this

theorem pairs (b : ℕ) (hb : 2 ≤ b) : Irrational (products b 2) := by
  simpa using pairs_sub_prime b 0 hb

end PrimeProducts
