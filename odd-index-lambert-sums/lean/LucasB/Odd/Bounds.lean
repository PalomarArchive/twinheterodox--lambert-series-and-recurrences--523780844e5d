module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasInd.Denom.Integrality
public import LucasB.Odd.Cap

@[expose] public section

/-!
# The local bounds with the new exponent `bNew K d` ([P] Theorem 5.1)

At `ε = 1`, for `d ≥ 1` (`nExp_one_eq`):

* `e(d) = d` for odd `d`, `d/2` for even `d` (`eW_one_odd`, `eW_one_even`);
* `nAlpha 1 1 K d = 0` for even `d` and `K − 1 − max(1, (d−1)/2)` for odd `d`, i.e. `K − 2` at `d = 1`
  and `rhoA K d` at odd `d ≥ 3`;
* so the old exponent `nExp 1 1 K d` is `cW' K + (K − 2)` (`d = 1`), `Wsum K (d/2)` or `0` (even `d`,
  according as `d/2 ≤ K`), `Wsum K d + rhoA K d` (odd `3 ≤ d ≤ K`), `rhoA K d` (odd `d > K`).

Hence `bNew K d` is, in every case, either `nExp 1 1 K d` itself or the minimum of `nExp 1 1 K d` and
one cap (`3K` for even `d` with `d/2 ≤ K`, `Bsum K d` for odd `3 ≤ d ≤ K`), and
`localBoundsNew` follows from `LucasInd.Denom.localBounds`, `odd_cap` and the even cap (a hypothesis
with exactly the statement of `LucasB.Even.even_cap`).
-/

open Polynomial Finset

namespace LucasB.Odd

open LucasInd LucasInd.Denom

variable (c₃ c₁ : ℤ)

/-! ### The old exponent at `ε = 1` -/

theorem eW_one (d : ℕ) (hd : 0 < d) : eW 1 d = d / Nat.gcd d 2 := by
  unfold eW
  rw [Int.cast_one, one_mul, orderOf_pow' _ two_ne_zero, ← (zetaC_primitive hd).eq_orderOf]

theorem eW_one_odd {d : ℕ} (hd : 0 < d) (hodd : d % 2 = 1) : eW 1 d = d := by
  have hc : Nat.Coprime d 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)
  rw [eW_one d hd, hc.gcd_eq_one, Nat.div_one]

theorem eW_one_even {d : ℕ} (hd : 0 < d) (heven : d % 2 = 0) : eW 1 d = d / 2 := by
  rw [eW_one d hd, Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero heven)]

theorem isAlphaRoot_one_iff {d : ℕ} (hd : 0 < d) (k : ℕ) : IsAlphaRoot 1 1 d k ↔ d ∣ 2 * k + 1 := by
  unfold IsAlphaRoot
  rw [Int.cast_one, one_mul, one_mul, ← pow_mul, ← pow_succ', (zetaC_primitive hd).pow_eq_one_iff_dvd]

theorem nAlpha_one_even {K d : ℕ} (hd : 0 < d) (heven : d % 2 = 0) : nAlpha 1 1 K d = 0 := by
  unfold nAlpha
  rw [dif_neg]
  rintro ⟨k, -, hk⟩
  rw [isAlphaRoot_one_iff hd] at hk
  have := (Nat.dvd_of_mod_eq_zero heven).trans hk
  omega

theorem nAlpha_one_odd {K d : ℕ} (hd : 0 < d) (hodd : d % 2 = 1) :
    nAlpha 1 1 K d = K - 1 - (d - 1) / 2 := by
  classical
  have hm : IsAlphaRoot 1 1 d ((d - 1) / 2) := by
    rw [isAlphaRoot_one_iff hd, show 2 * ((d - 1) / 2) + 1 = d by omega]
  unfold nAlpha
  by_cases h : ∃ k, k ≤ K - 2 ∧ IsAlphaRoot 1 1 d k
  · rw [dif_pos h]
    have hfind : Nat.find h = (d - 1) / 2 := by
      have h₁ := (Nat.find_spec h).1
      have h₂ := Nat.le_of_dvd (by omega) ((isAlphaRoot_one_iff hd _).mp (Nat.find_spec h).2)
      exact le_antisymm (Nat.find_min' h ⟨by omega, hm⟩) (by omega)
    rw [hfind]
  · rw [dif_neg h]
    have hlt : ¬ (d - 1) / 2 ≤ K - 2 := fun hle => h ⟨_, hle, hm⟩
    omega

theorem clusterSize_one (K : ℕ) : clusterSize K 1 1 = K := by
  simp [clusterSize, Nat.mod_one]

theorem nW_one_eq {K d : ℕ} : nW 1 K d = if 1 ≤ eW 1 d ∧ eW 1 d ≤ K then Wsum K (eW 1 d) else 0 :=
  rfl

/-- The old exponent `nExp 1 1 K d`, case by case. -/
theorem nExp_one_eq {K d : ℕ} (hd : 1 ≤ d) :
    nExp 1 1 K d =
      if d = 1 then cW' K + (K - 1)
      else if d % 2 = 0 then (if d / 2 ≤ K then Wsum K (d / 2) else 0)
      else if d ≤ K then Wsum K d + rhoA K d
      else rhoA K d := by
  unfold nExp
  rw [nW_one_eq]
  by_cases h1 : d = 1
  · subst h1
    rw [if_pos rfl, eW_one_odd one_pos rfl, nAlpha_one_odd one_pos rfl]
    have hW : Wsum K 1 = cW' K := by
      simp [Wsum, clusterSize_one]
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK; simp [cW']
    · rw [if_pos ⟨le_rfl, hK⟩, hW]
      congr 1
  · rw [if_neg h1]
    by_cases h2 : d % 2 = 0
    · rw [if_pos h2, eW_one_even (by omega) h2, nAlpha_one_even (by omega) h2, add_zero]
      by_cases h3 : d / 2 ≤ K
      · rw [if_pos ⟨by omega, h3⟩, if_pos h3]
      · rw [if_neg (fun h => h3 h.2), if_neg h3]
    · have hodd : d % 2 = 1 := by omega
      rw [if_neg h2, eW_one_odd (by omega) hodd, nAlpha_one_odd (by omega) hodd]
      by_cases h3 : d ≤ K
      · rw [if_pos ⟨hd, h3⟩, if_pos h3]; rfl
      · rw [if_neg (fun h => h3 h.2), if_neg h3, zero_add]; rfl

theorem pow_min_mem {ω : ℂ} {x : RatFunc ℂ} {a b : ℕ} (ha : uniformizer ω ^ a * x ∈ regularAt ω)
    (hb : uniformizer ω ^ b * x ∈ regularAt ω) : uniformizer ω ^ min a b * x ∈ regularAt ω := by
  rcases le_total a b with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-- The local bounds with the new exponent `bNew K d` (the hypothesis of the descent). -/
def LocalBoundsNew : Prop :=
  ∀ K i d : ℕ, d ∈ Icc 1 (4 * K) → ∀ ω : ℂ, IsPrimitiveRoot ω d →
    uniformizer ω ^ bNew K d * (Delta 1 1 c₃ c₁ (RatFunc.X : RatFunc ℂ) K).coeff i ∈ regularAt ω

/-- **[P] Theorem 5.1**: the local bounds with exponent `bNew K d`, given the even cap `3K`
(the hypothesis `heven` has exactly the statement of `LucasB.Even.even_cap`). -/
theorem localBoundsNew
    (heven : ∀ (K i d : ℕ), 2 ≤ d → d % 2 = 0 → d / 2 ≤ K → ∀ (ω : ℂ), IsPrimitiveRoot ω d →
      uniformizer ω ^ (3 * K) * (Delta 1 1 c₃ c₁ (RatFunc.X : RatFunc ℂ) K).coeff i ∈ regularAt ω) :
    LocalBoundsNew c₃ c₁ := by
  intro K i d hd ω hω
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  have hold := localBounds (Or.inl rfl) (Or.inl rfl) c₃ c₁ K i d hd ω hω
  rw [nExp_one_eq hd1] at hold
  unfold bNew
  rw [if_neg (by omega)]
  by_cases h1 : d = 1
  · rw [if_pos h1] at hold ⊢; exact hold
  rw [if_neg h1] at hold ⊢
  by_cases h2 : d % 2 = 0
  · rw [if_pos h2] at hold ⊢
    by_cases h3 : d / 2 ≤ K
    · rw [if_pos h3] at hold ⊢
      exact pow_min_mem hold (heven K i d (by omega) h2 h3 ω hω)
    · rw [if_neg h3] at hold ⊢; exact hold
  rw [if_neg h2] at hold ⊢
  by_cases h3 : d ≤ K
  · rw [if_pos h3] at hold ⊢
    exact pow_min_mem hold (odd_cap c₃ c₁ K i d (by omega) (by omega) h3 ω hω)
  · rw [if_neg h3] at hold ⊢; exact hold

end LucasB.Odd
