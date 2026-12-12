module

public import PrimeProducts.Expansion

@[expose] public section
noncomputable section
namespace PrimeProducts
open Finset

open PrimePowersLambert

theorem prime_case (b : ℕ) (hb : 2 ≤ b) : Irrational (products b 1) := by
  let P := {p : ℕ | Nat.Prime p}
  have he : products b 1 = atPower b 1 (choosePrimes P) := by
    apply tsum_congr
    intro p
    by_cases h : p.Prime <;> simp [layer_prime,primePart,choosePrimes,P,h]
  rintro ⟨q,hq⟩
  have h := independent_powers b {1} (fun _ => P) (fun _ => 1) (-q) hb
    (by simp) (fun _ _ => ⟨Nat.infinite_setOfPred_prime,fun _ h => h⟩)
    (by simp [← he,hq])
  exact one_ne_zero (h.2 1 (mem_singleton_self _))

theorem linear_case (b : ℕ) (hb : 2 ≤ b) (c r : ℚ) (hc : c ≠ 0) :
    Irrational ((c:ℝ)*products b 1 + r) := by
  rintro ⟨q,hq⟩
  apply prime_case _ hb
  refine ⟨(q-r)/c,?_⟩
  push_cast
  rw [div_eq_iff (by exact_mod_cast hc)]
  linarith

end PrimeProducts
