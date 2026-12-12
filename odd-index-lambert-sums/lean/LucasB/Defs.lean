module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasInd.Defs

@[expose] public section

/-!
# Definitions for `LucasB` (fixed before the proofs were written)

The construction is `LucasU`'s with `ε = 1` (`w = τ²`, `ρ = τ`), evaluated at the rational point
`τ = 1/b`.  Paper: [P] = S. Krisman, *The series ∑ b^{3n}/(b^{2n}−1)^3 is irrational for every integer b ≥ 2*.

* `Xib b = ∑_{n ≥ 1} b^{3n} / (b^{2n} − 1)^3`, the number of the main theorem.
* `Gc K = K²(K+1) − K(K+1)(K+2)/6`, the `b`-adic content exponent ([P] Prop 3.1).
* `cT`, `cT'`: the cluster costs `c̃`, `c̃′` ([P] §5); `Wsum`, `Bsum`, `rhoA`; `bNew K d`, the new local
  exponent ([P] Theorem 5.1); `CKnew K = ∏_{d=1}^{4K} Φ_d^{bNew K d}`.
-/

open Polynomial Finset

namespace LucasB

open LucasInd

/-- The number of the main theorem: `Ξ_b = ∑_{n≥1} b^{3n} / (b^{2n} − 1)^3`. -/
noncomputable def Xib (b : ℕ) : ℝ := ∑' n : ℕ, (b : ℝ) ^ (3 * (n + 1)) / ((b : ℝ) ^ (2 * (n + 1)) - 1) ^ 3

/-- The `b`-adic content exponent `G(K) = K²(K+1) − K(K+1)(K+2)/6`. -/
def Gc (K : ℕ) : ℕ := K ^ 2 * (K + 1) - K * (K + 1) * (K + 2) / 6

/-- `c̃(m) = 1 + ∑_{j=0}^{m−2} max(1, m + 2 − 2j)` (natural subtraction truncates at `0`). -/
def cT (m : ℕ) : ℕ := (∑ j ∈ range (m - 1), max 1 (m + 2 - 2 * j)) + 1

/-- `c̃′(m) = ∑_{j=0}^{m−1} max(1, m + 2 − 2j)`. -/
def cT' (m : ℕ) : ℕ := ∑ j ∈ range m, max 1 (m + 2 - 2 * j)

/-- The cluster bound `W = ∑_{r=1}^{e−1} c(m_r) + c′(m_e)` for the `K` poles modulo `e`. -/
def Wsum (K e : ℕ) : ℕ :=
  (∑ r ∈ Icc 1 (e - 1), cW (clusterSize K e r)) + cW' (clusterSize K e e)

/-- The bound `B = ∑_{r=1}^{d−1} c̃(m_r) + c̃′(m_d)` (odd `d ≤ K`, so `e = d`). -/
def Bsum (K d : ℕ) : ℕ :=
  (∑ r ∈ Icc 1 (d - 1), cT (clusterSize K d r)) + cT' (clusterSize K d d)

/-- The α-rank `ρ_d = max(0, K − 1 − k_min(d))` with `k_min(d) = (d − 1)/2` for odd `d ≥ 3`. -/
def rhoA (K d : ℕ) : ℕ := K - 1 - (d - 1) / 2

/-- The new local exponent `b_{K,d}` ([P] Theorem 5.1), for the sign `ε = 1`. -/
def bNew (K d : ℕ) : ℕ :=
  if d = 0 then 0
  else if d = 1 then cW' K + (K - 1)
  else if d % 2 = 0 then (if d / 2 ≤ K then min (Wsum K (d / 2)) (3 * K) else 0)
  else if d ≤ K then min (Wsum K d + rhoA K d) (Bsum K d)
  else rhoA K d

/-- The new clearing polynomial `C_K(τ) = ∏_{d=1}^{4K} Φ_d(τ)^{b_{K,d}} ∈ ℤ[τ]`. -/
noncomputable def CKnew (K : ℕ) : ℤ[X] := ∏ d ∈ Icc 1 (4 * K), cyclotomic d ℤ ^ bNew K d

end LucasB
