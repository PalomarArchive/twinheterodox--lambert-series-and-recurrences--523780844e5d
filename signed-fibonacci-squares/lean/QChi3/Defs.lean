module

public import Mathlib

@[expose] public section

/- Adapted for Lean 4.36.0 from telaviv/q-chi3-irrationality at e271c56. See NOTICE. -/

/-!
# Definitions for the χ₋₃ Lambert series (frozen)

Source: the proof sketch behind the paper (numbering: `README.md`, "Numbering"), cited [P].
The target is `ξ(b) = Σ_{m≥1} m b^m/(b^{2m}+b^m+1) = Σ_{n≥1} χ₋₃(n) b^n/(b^n−1)²`.

The construction ([P] §1): with `q = 1/b`, `w = q³`, `L(h) = Σ_n χ(n) (θh)(q^n)`, `θ = s d/ds`,
* `L(s^m) = ν_m = m b^m/(b^{2m}+b^m+1)`;
* `L(1/(1 − w^a s)) = ξ − S_{3a}`, where `S_N = Σ_{n≤N} χ(n) g(q^n) = Σ_{n≤N} χ(n) g(b^n)` (`g(1/y) = g(y)`);
* `D_M(s) = Π_{a≤M}(1 − w^a s) = (−1)^M κ⁻¹ F(s)`, `F(s) = Π_{a≤M}(s − b^{3a})`, `κ = b^{3M(M+1)/2}`;
* `Δ_{K,M}(X) = det[L_X(s^{i+j}/D_M)]_{i,j<K}`, with `M ≤ K` poles; the proof uses `M = ⌊7K/8⌋`.

The layout follows uplift-universal's QCatalan formalisation (Apache-2.0; see `NOTICE_UPLIFT.md`), with the
character modulo four replaced by the character modulo three, nodes `p^{2a}` by `b^{3a}`, and `M` poles instead of `K`.
**This file is frozen: workers must not edit it.**
-/

open Polynomial Finset

namespace QChi3

/-- The nontrivial character modulo three. -/
def chi (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- The summand `m b^m/(b^{2m}+b^m+1)`. -/
noncomputable def term (b n : ℕ) : ℝ :=
  (n : ℝ) * (b : ℝ) ^ n / ((b : ℝ) ^ (2 * n) + (b : ℝ) ^ n + 1)

/-- The target `ξ(b)`, indexed from one by the shift `n + 1`. -/
noncomputable def xi (b : ℕ) : ℝ := ∑' n : ℕ, term b (n + 1)

/-- The polynomial moments `ν_j = L(s^j)`. -/
def nu (b j : ℕ) : ℚ := (j : ℚ) * (b : ℚ) ^ j / ((b : ℚ) ^ (2 * j) + (b : ℚ) ^ j + 1)

/-- `g(y) = y/(1-y)²`. -/
def g2 (y : ℚ) : ℚ := y / (1 - y) ^ 2

/-- The finite tails `S_N = Σ_{n≤N} χ(n) g(b^n)`. -/
def S (b N : ℕ) : ℚ := ∑ n ∈ Icc 1 N, (chi n : ℚ) * g2 ((b : ℚ) ^ n)

/-- The functional on polynomials. -/
def Lpoly (b : ℕ) (f : ℚ[X]) : ℚ := ∑ j ∈ f.support, f.coeff j * nu b j

/-- The monic denominator with nodes `r_a = b^{3a}`, `1 ≤ a ≤ M`. -/
noncomputable def F (b M : ℕ) : ℚ[X] := ∏ a ∈ Icc 1 M, (X - C ((b : ℚ) ^ (3 * a)))

/-- The residue `r_a^k / F′(r_a)`. -/
noncomputable def res (b M k a : ℕ) : ℚ :=
  (b : ℚ) ^ (3 * a * k) / (derivative (F b M)).eval ((b : ℚ) ^ (3 * a))

/-- Constant part of `L_X(s^k/F)`: polynomial quotient plus the tails at the poles
(`L_X(1/(s − r_a)) = −(X − S_{3a})/r_a`). -/
noncomputable def mConst (b M k : ℕ) : ℚ :=
  Lpoly b (X ^ k /ₘ F b M) + ∑ a ∈ Icc 1 M, res b M k a * S b (3 * a) / (b : ℚ) ^ (3 * a)

/-- Coefficient of `X` in `L_X(s^k/F)`. -/
noncomputable def mLin (b M k : ℕ) : ℚ := -∑ a ∈ Icc 1 M, res b M k a / (b : ℚ) ^ (3 * a)

/-- `1/D_M = (−1)^M κ / F`, `κ = b^{3M(M+1)/2}`. -/
def nrm (b M : ℕ) : ℚ := (-1) ^ M * (b : ℚ) ^ (3 * (M * (M + 1) / 2))

noncomputable def hankelLin (b K M : ℕ) : Matrix (Fin K) (Fin K) ℚ :=
  Matrix.of fun i j => nrm b M * mLin b M (i.val + j.val)

noncomputable def hankelConst (b K M : ℕ) : Matrix (Fin K) (Fin K) ℚ :=
  Matrix.of fun i j => nrm b M * mConst b M (i.val + j.val)

/-- `Δ_{K,M}(X) = det[L_X(s^{i+j}/D_M)]_{i,j<K}`. -/
noncomputable def Delta (b K M : ℕ) : ℚ[X] :=
  Matrix.det ((X : ℚ[X]) • (hankelLin b K M).map C + (hankelConst b K M).map C)

noncomputable def DeltaR (b K M : ℕ) (x : ℝ) : ℝ := aeval x (Delta b K M)

/-- The number of poles used in the proof, `M = ⌊7K/8⌋`. -/
def Mk (K : ℕ) : ℕ := 7 * K / 8

/-! ### Exponents -/

/-- Node exponents `e(m) = ⌈3m/2⌉ − 1` (the integers `1, 2, 4, 5, 7, …` prime to 3). -/
def eNode (m : ℕ) : ℕ := (3 * m + 1) / 2 - 1

/-- `a_j = Σ_{u≤j} e(⌈u/2⌉)` (double-root basis). -/
def aj (j : ℕ) : ℕ := ∑ u ∈ Icc 1 j, eNode ((u + 1) / 2)

/-- The decay exponent `2 Σ_{j<K} a_j` ([P] Prop 2). -/
def bK (K : ℕ) : ℕ := 2 * ∑ j ∈ range K, aj j

/-- The base-`b` content exponent `(3/2) M(M+1)(K−1)` ([P] Prop 4). -/
def contentExp (K M : ℕ) : ℕ := 3 * (M * (M + 1) / 2) * (K - 1)

/-- Size of the cluster `{a ≤ M : a ≡ l mod e}` for `1 ≤ l ≤ e ≤ M`. -/
def clusterSize (M e l : ℕ) : ℕ := (M - l) / e + 1

/-- Case A2 weights `γ_{l,j}` ([P] §5), with the exception rows `3l < d`. -/
def gammaA (d M l j : ℕ) : ℕ :=
  if 3 * l < d ∧ j + 1 = clusterSize M d l then 0 else clusterSize M d l + 1 - 2 * j

/-- The local exponent `Ē(d)` at primitive `d`-th roots of unity ([P] §5, cases A1, A2, B). -/
def Ebar (K M d : ℕ) : ℕ :=
  if d = 0 then 0 else
  if d % 3 ≠ 0 then
    if M ≤ d then 2 * ((M + 1) - (d + 2) / 3)
    else ∑ l ∈ Icc 1 d, ∑ j ∈ range (clusterSize M d l), gammaA d M l j
  else
    (if d / 3 + 1 ≤ M then ∑ l ∈ Icc 1 (d / 3), (clusterSize M (d / 3) l - 1) ^ 2 / 4 else 0)
      + (2 * K - M - d / 3 - 1)

noncomputable def Phi (b d : ℕ) : ℤ := (cyclotomic d ℤ).eval (b : ℤ)

/-- The cyclotomic denominator `C_K(b) = Π_{d ≤ 6K} Φ_d(b)^{Ē(d)}`. -/
noncomputable def CK (b K M : ℕ) : ℤ := ∏ d ∈ Icc 1 (6 * K), Phi b d ^ Ebar K M d

end QChi3
