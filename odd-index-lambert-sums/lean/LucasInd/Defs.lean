module

/- Adapted from LucasInd at 56f890cf97e2e2a2e260929cf6ce8d6b90476014.
   Ported to Lean 4.36 for the odd-index Lambert argument. See LICENSE and NOTICE. -/
public import Mathlib

@[expose] public section

-- Generalised from lean_lucasu LucasU/Defs.lean (adds the sign δ of ρ and the operator c₃ θ(θ+1) + c₁).

/-!
# Definitions for the ℚ-linear independence of `1, ∑ δⁿ/U_n, ∑ (δε)ⁿ/U_n³`

Written proof: `handoff/fibzeta/indep/PROOF_INDEP.md`, a delta over `handoff/fibzeta/pell/PROOF_U.md`
(which generalises `handoff/fibzeta/PROOF.md`).  This library generalises `lean_lucasu` (`LucasU`), the
case `δ = ε`, `(c₃, c₁) = (1, 0)`.

The algebraic construction is written over a field `𝕜` with signs `ε, δ : ℤ` (`ε = ±1` the norm of the unit,
`δ = ±1` the sign of the weight `ρ`), integers `c₃, c₁` (the operator `𝒫 = c₃ θ(θ+1) + c₁`), and a parameter
`τ : 𝕜`.  With `w = ε τ²` and `ρ = δ τ`:

* `alpha ε δ τ k = ρ w^k`, `nu ε δ c₃ c₁ τ k = (c₃ k(k+1) + c₁) α_k/(1 − α_k)` (moments `L(s^k)`, `k ≥ 0`);
* `psi ε δ c₃ c₁ τ N = ρ^N (2 c₃ w^N/(1 − w^N)³ + c₁/(1 − w^N))`, `S … a = ∑_{N ≤ a} ψ_N`;
* `node ε τ a = w^{−a}` (the poles of `1/D_K`), `F ε τ K = ∏ (s − x_a)` (monic),
  `D_K(s) = ∏ (1 − w^a s) = (−1)^K w^{A_K} F(s)`;
* `L_X(1/(1 − w^a s)) = ρ^{−a}(X − S_a)`, i.e. `L_X(1/(s − x_a)) = −(εδτ)^a (X − S_a)` (`w/ρ = εδτ`);
* `Delta ε δ c₃ c₁ τ K = det [L_X(s^{i+j}/D_K)]_{0 ≤ i,j < K} ∈ 𝕜[X]`.

At `τ = t = 1/α`: `ψ_N = (2 c₃ (δε)^N/U_N³ + c₁ D δ^N/U_N)/(D√D)`.
-/

open Polynomial Finset

namespace LucasInd

/-! ### The generic construction -/

section Generic

variable {𝕜 : Type*} [Field 𝕜]

/-- `w = ε τ²`. -/
def wpar (ε : ℤ) (τ : 𝕜) : 𝕜 := (ε : 𝕜) * τ ^ 2

/-- `α_k = ρ w^k = (δ τ)(ε τ²)^k`. -/
def alpha (ε δ : ℤ) (τ : 𝕜) (k : ℕ) : 𝕜 := ((δ : 𝕜) * τ) * wpar ε τ ^ k

/-- The polynomial moments `ν_k = L(s^k) = (c₃ k(k+1) + c₁) α_k/(1 − α_k)` (`k ≥ 0`). -/
def nu (ε δ c₃ c₁ : ℤ) (τ : 𝕜) (k : ℕ) : 𝕜 :=
  ((c₃ : 𝕜) * ((k : 𝕜) * ((k : 𝕜) + 1)) + (c₁ : 𝕜)) * alpha ε δ τ k / (1 - alpha ε δ τ k)

/-- `ψ_N = ρ^N (2 c₃ w^N/(1 − w^N)³ + c₁/(1 − w^N))`. -/
def psi (ε δ c₃ c₁ : ℤ) (τ : 𝕜) (N : ℕ) : 𝕜 :=
  ((δ : 𝕜) * τ) ^ N *
    (2 * (c₃ : 𝕜) * wpar ε τ ^ N / (1 - wpar ε τ ^ N) ^ 3 + (c₁ : 𝕜) / (1 - wpar ε τ ^ N))

/-- The partial sums `S_a = ∑_{N=1}^a ψ_N`. -/
def S (ε δ c₃ c₁ : ℤ) (τ : 𝕜) (a : ℕ) : 𝕜 := ∑ N ∈ Icc 1 a, psi ε δ c₃ c₁ τ N

/-- The pole `x_a = w^{−a}` of `1/D_K`. -/
def node (ε : ℤ) (τ : 𝕜) (a : ℕ) : 𝕜 := (wpar ε τ ^ a)⁻¹

/-- `F_K(s) = ∏_{a=1}^K (s − x_a)` (monic). -/
noncomputable def F (ε : ℤ) (τ : 𝕜) (K : ℕ) : 𝕜[X] := ∏ a ∈ Icc 1 K, (X - C (node ε τ a))

/-- The functional on polynomials: `L(∑ c_j s^j) = ∑ c_j ν_j`. -/
noncomputable def Lpoly (ε δ c₃ c₁ : ℤ) (τ : 𝕜) (f : 𝕜[X]) : 𝕜 :=
  ∑ j ∈ f.support, f.coeff j * nu ε δ c₃ c₁ τ j

/-- The residue coefficient `x_a^k / F_K'(x_a)` of `s^k/F_K` at `x_a`. -/
noncomputable def res (ε : ℤ) (τ : 𝕜) (K k a : ℕ) : 𝕜 :=
  node ε τ a ^ k / (derivative (F ε τ K)).eval (node ε τ a)

/-- `w/ρ = εδτ`: `L_X(1/(s − x_a)) = −(εδτ)^a (X − S_a)`. -/
def wrho (ε δ : ℤ) (τ : 𝕜) : 𝕜 := ((ε * δ : ℤ) : 𝕜) * τ

/-- Constant term (in `X`) of `L_X(s^k/F_K)`. -/
noncomputable def mConst (ε δ c₃ c₁ : ℤ) (τ : 𝕜) (K k : ℕ) : 𝕜 :=
  Lpoly ε δ c₃ c₁ τ (X ^ k /ₘ F ε τ K) +
    ∑ a ∈ Icc 1 K, res ε τ K k a * wrho ε δ τ ^ a * S ε δ c₃ c₁ τ a

/-- Coefficient of `X` in `L_X(s^k/F_K)`: `−∑_a res_a (εδτ)^a`. -/
noncomputable def mLin (ε δ : ℤ) (τ : 𝕜) (K k : ℕ) : 𝕜 :=
  -∑ a ∈ Icc 1 K, res ε τ K k a * wrho ε δ τ ^ a

/-- `A_K = K(K+1)/2`. -/
def AK (K : ℕ) : ℕ := K * (K + 1) / 2

/-- The normalisation `1/D_K = nrm · 1/F_K`, `nrm = (−1)^K w^{−A_K}`. -/
def nrm (ε : ℤ) (τ : 𝕜) (K : ℕ) : 𝕜 := (-1) ^ K * (wpar ε τ ^ AK K)⁻¹

/-- The `X`-coefficient matrix of `[L_X(s^{i+j}/D_K)]`. -/
noncomputable def hankelLin (ε δ : ℤ) (τ : 𝕜) (K : ℕ) : Matrix (Fin K) (Fin K) 𝕜 :=
  Matrix.of fun i j => nrm ε τ K * mLin ε δ τ K (i.val + j.val)

/-- The constant-coefficient matrix of `[L_X(s^{i+j}/D_K)]`. -/
noncomputable def hankelConst (ε δ c₃ c₁ : ℤ) (τ : 𝕜) (K : ℕ) : Matrix (Fin K) (Fin K) 𝕜 :=
  Matrix.of fun i j => nrm ε τ K * mConst ε δ c₃ c₁ τ K (i.val + j.val)

/-- `Δ_K(X) = det [L_X(s^{i+j}/D_K)]_{0 ≤ i,j < K} ∈ 𝕜[X]`. -/
noncomputable def Delta (ε δ c₃ c₁ : ℤ) (τ : 𝕜) (K : ℕ) : 𝕜[X] :=
  Matrix.det ((X : 𝕜[X]) • (hankelLin ε δ τ K).map C + (hankelConst ε δ c₃ c₁ τ K).map C)

end Generic

/-! ### The real side, for a general `t` -/

/-- `Ξ(t) = ∑_{N ≥ 1} ψ_N(t)`. -/
noncomputable def XiR (ε δ c₃ c₁ : ℤ) (t : ℝ) : ℝ := ∑' N : ℕ, psi ε δ c₃ c₁ t (N + 1)

/-- `𝒫h = c₃ θ(θ+1)h + c₁ h = c₃ (s² h'' + 2 s h') + c₁ h` (`θ = s d/ds`). -/
noncomputable def opP (c₃ c₁ : ℤ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  (c₃ : ℝ) * (s ^ 2 * deriv (deriv h) s + 2 * s * deriv h s) + (c₁ : ℝ) * h s

/-- The real functional `L(h) = ∑_{n ≥ 1} ρⁿ [𝒫h](wⁿ)`, `ρ = δ t`, `w = ε t²`. -/
noncomputable def Lfun (ε δ c₃ c₁ : ℤ) (t : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, ((δ : ℝ) * t) ^ (n + 1) * opP c₃ c₁ h (wpar ε t ^ (n + 1))

/-- `D_K(s) = ∏_{a=1}^K (1 − w^a s)`. -/
noncomputable def DK (ε : ℤ) (t : ℝ) (K : ℕ) (s : ℝ) : ℝ :=
  ∏ a ∈ Icc 1 K, (1 - wpar ε t ^ a * s)

/-! ### Lucas sequences of quadratic units -/

/-- Admissible parameters: `E = 1, a ≥ 1` (unit of norm `−1`) or `E = −1, a ≥ 3` (norm `+1`). -/
def Admissible (a : ℕ) (E : ℤ) : Prop := (E = 1 ∧ 1 ≤ a) ∨ (E = -1 ∧ 3 ≤ a)

/-- `U_0 = 0`, `U_1 = 1`, `U_{n+2} = a U_{n+1} + E U_n`. -/
def Useq (a : ℕ) (E : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => a * Useq a E (n + 1) + E * Useq a E n

/-- The weight-1 sum `A_δ = ∑_{n ≥ 1} δⁿ/U_n`. -/
noncomputable def sumA (a : ℕ) (E δ : ℤ) : ℝ :=
  ∑' n : ℕ, (δ : ℝ) ^ (n + 1) / ((Useq a E (n + 1) : ℤ) : ℝ)

/-- The weight-3 sum `B_δ = ∑_{n ≥ 1} (δε)ⁿ/U_n³`, with `ε = −E`. -/
noncomputable def sumB (a : ℕ) (E δ : ℤ) : ℝ :=
  ∑' n : ℕ, ((δ * -E : ℤ) : ℝ) ^ (n + 1) / ((Useq a E (n + 1) : ℤ) : ℝ) ^ 3

/-- The discriminant `D = a² + 4E`. -/
def discr (a : ℕ) (E : ℤ) : ℤ := (a : ℤ) ^ 2 + 4 * E

/-- The unit `α = (a + √D)/2 > 1`. -/
noncomputable def alphaR (a : ℕ) (E : ℤ) : ℝ := ((a : ℝ) + √((discr a E : ℤ) : ℝ)) / 2

/-- `t = 1/α`. -/
noncomputable def tU (a : ℕ) (E : ℤ) : ℝ := (alphaR a E)⁻¹

/-! ### Quantities of the real decay bound -/

/-- `a_j = ∑_{u=1}^{j} ⌈u/3⌉`. -/
def aj (j : ℕ) : ℕ := ∑ u ∈ Icc 1 j, (u + 2) / 3

/-- `b_K = 2 ∑_{j<K} a_j`; `|Δ_K(Ξ)| ≲ |w|^{b_K} = t^{2 b_K}`. -/
def bK (K : ℕ) : ℕ := 2 * ∑ j ∈ range K, aj j

/-! ### The cyclotomic exponents -/

/-- The cluster cost `c(m)`. -/
def cW (m : ℕ) : ℕ := ∑ j ∈ range (m - 1), (m + 2 - 2 * j)

/-- The cluster cost `c′(m)` (the cluster `r = e`). -/
def cW' (m : ℕ) : ℕ := ∑ j ∈ range m, (m + 2 - 2 * j)

/-- The size `m_r = #{a ∈ [1, K] : a ≡ r (mod e)}`. -/
def clusterSize (K e r : ℕ) : ℕ := ((Icc 1 K).filter (fun a => a % e = r % e)).card

/-- The chosen primitive `d`-th root of unity `exp(2πi/d)`. -/
noncomputable def zetaC (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

/-- `e(d)`: the order of `w(ζ) = ε ζ²` for a primitive `d`-th root `ζ` (type (W)). -/
noncomputable def eW (ε : ℤ) (d : ℕ) : ℕ := orderOf ((ε : ℂ) * zetaC d ^ 2)

/-- Type (α): `α_k(ζ) = (δ ζ)(ε ζ²)^k = 1` for `ζ = zetaC d`. -/
def IsAlphaRoot (ε δ : ℤ) (d k : ℕ) : Prop := ((δ : ℂ) * zetaC d) * ((ε : ℂ) * zetaC d ^ 2) ^ k = 1

open Classical in
/-- The α-part of the local exponent: `max(0, K − 1 − k_min(d))` if some `0 ≤ k ≤ K − 2` has
`α_k(ζ) = 1` (`k_min` the least such `k`), else `0`. -/
noncomputable def nAlpha (ε δ : ℤ) (K d : ℕ) : ℕ :=
  if h : ∃ k, k ≤ K - 2 ∧ IsAlphaRoot ε δ d k then K - 1 - Nat.find h else 0

open Classical in
/-- The W-part of the local exponent: if `e = e(d) ≤ K`, `∑_{r=1}^{e−1} c(m_r) + c′(m_e)`, else `0`. -/
noncomputable def nW (ε : ℤ) (K d : ℕ) : ℕ :=
  if 1 ≤ eW ε d ∧ eW ε d ≤ K then
    (∑ r ∈ Icc 1 (eW ε d - 1), cW (clusterSize K (eW ε d) r)) + cW' (clusterSize K (eW ε d) (eW ε d))
  else 0

/-- The local exponent `b_{K,d}`. -/
noncomputable def nExp (ε δ : ℤ) (K d : ℕ) : ℕ := nW ε K d + nAlpha ε δ K d

/-- The clearing polynomial `C_K(τ) = ∏_{d=1}^{4K} Φ_d(τ)^{b_{K,d}} ∈ ℤ[τ]`. -/
noncomputable def CKpoly (ε δ : ℤ) (K : ℕ) : ℤ[X] := ∏ d ∈ Icc 1 (4 * K), cyclotomic d ℤ ^ nExp ε δ K d

end LucasInd
