module

/- Adapted from LucasB at 51aae2c919b2d295fd15a8d74e32bd33c81c0a57.
   Ported to Lean 4.36 and adapted to the mixed moments of LucasInd. See LICENSE and NOTICE. -/
public import LucasB.Cost.Odd

@[expose] public section

/-!
# The even part `∑_{e ≤ 2K} φ(2e) b_{K,2e}` ([P] Prop 6.5(ii), even `d = 2e`; `I_e = 21/32`)

Pieces (with `κ_e = 4/π²`, `a(e) = φ(2e)`): `(0, K/4]` with `b ≤ 3K` (main `3/16`), `(K/4, K]` with
`b ≤ W ≤ 4K − 4e + 3` (main `9/8`), `(K, 2K]` with `b = 0`.  Total main `κ_e K³ · 21/16 = κ_e K³ · 2 I_e`.
-/

open Finset

namespace LucasB.Cost

open LucasInd

/-- The constant `κ_e = 4/π²`. -/
noncomputable def ke : ℝ := 4 / Real.pi ^ 2

/-- The error constant of the even part. -/
noncomputable def Ceven : ℝ := pieceM ke 5 3 0 0 + pieceM ke 5 4 (-4) 3

theorem even_part {K : ℕ} (hK : 1 ≤ K) :
    ∑ e ∈ Ioc 0 (2 * K), (Nat.totient (2 * e) : ℝ) * bNew K (2 * e) ≤
      ke * (K : ℝ) ^ 3 * (21 / 16) + Ceven * (K : ℝ) ^ 2 * (1 + Real.log K) := by
  have e1 := Finset.sum_Ioc_consecutive (fun e => (Nat.totient (2 * e) : ℝ) * bNew K (2 * e)) (Nat.zero_le (K / 4)) (by omega : K / 4 ≤ 2 * K)
  have e2 := Finset.sum_Ioc_consecutive (fun e => (Nat.totient (2 * e) : ℝ) * bNew K (2 * e)) (by omega : K / 4 ≤ K) (by omega : K ≤ 2 * K)
  have ha : ∀ n ∈ Ioc 0 (2 * K), (0 : ℝ) ≤ Nat.totient (2 * n) := fun n _ => by positivity
  -- `(0, K/4]`
  have p1 : ∑ e ∈ Ioc 0 (K / 4), (Nat.totient (2 * e) : ℝ) * bNew K (2 * e) ≤
      ke * (K : ℝ) ^ 3 * (3 / 16) + pieceM ke 5 3 0 0 * (K : ℝ) ^ 2 * (1 + Real.log K) := by
    have h1 : ∑ e ∈ Ioc 0 (K / 4), (Nat.totient (2 * e) : ℝ) * bNew K (2 * e) ≤
        ∑ e ∈ Ioc 0 (K / 4), (Nat.totient (2 * e) : ℝ) * (3 * K + 0 * e + 0) := by
      refine sum_mul_le_of (fun n _ => by positivity) fun e he _ => ?_
      have := bNew_even_le_three (K := K) (mem_Ioc.mp he).1
      have c : ((bNew K (2 * e) : ℕ) : ℝ) ≤ ((3 * K : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at c; linarith
    refine h1.trans ?_
    obtain ⟨v1, v2⟩ := frac_bounds K 4 (by norm_num)
    push_cast at v1 v2
    have h := piece_le asym_even (by positivity) (by norm_num) hK 3 0 0 (x := 0) (y := 1 / 4)
      (u := 0) (v := K / 4) (Nat.zero_le _) le_rfl (by norm_num) (by norm_num)
      (by simp) (by simp) (by linarith) (by linarith)
    rw [show (3 : ℝ) * ((1 / 4) ^ 2 - 0 ^ 2) + 2 / 3 * 0 * ((1 / 4) ^ 3 - 0 ^ 3) = 3 / 16 by norm_num] at h
    unfold ke
    linarith
  -- `(K/4, K]`
  have p2 : ∑ e ∈ Ioc (K / 4) K, (Nat.totient (2 * e) : ℝ) * bNew K (2 * e) ≤
      ke * (K : ℝ) ^ 3 * (9 / 8) + pieceM ke 5 4 (-4) 3 * (K : ℝ) ^ 2 * (1 + Real.log K) := by
    have h1 : ∑ e ∈ Ioc (K / 4) K, (Nat.totient (2 * e) : ℝ) * bNew K (2 * e) ≤
        ∑ e ∈ Ioc (K / 4) K, (Nat.totient (2 * e) : ℝ) * (4 * K + (-4) * e + 3) := by
      refine sum_mul_le_of (fun n _ => by positivity) fun e he _ => ?_
      have he' := mem_Ioc.mp he
      have := bNew_even_mid (by omega : 1 ≤ e) he'.2 (by omega)
      linarith
    refine h1.trans ?_
    obtain ⟨u1, u2⟩ := frac_bounds K 4 (by norm_num)
    push_cast at u1 u2
    have h := piece_le asym_even (by positivity) (by norm_num) hK 4 (-4) 3 (x := 1 / 4) (y := 1)
      (u := K / 4) (v := K) (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith) (by linarith)
    rw [show (4 : ℝ) * (1 ^ 2 - (1 / 4) ^ 2) + 2 / 3 * -4 * (1 ^ 3 - (1 / 4) ^ 3) = 9 / 8 by norm_num] at h
    unfold ke
    linarith
  -- `(K, 2K]`
  have p3 : ∑ e ∈ Ioc K (2 * K), (Nat.totient (2 * e) : ℝ) * bNew K (2 * e) = 0 :=
    Finset.sum_eq_zero fun e he => by simp [bNew_even_big (mem_Ioc.mp he).1]
  rw [← e1, ← e2, p3]
  unfold Ceven
  linarith

end LucasB.Cost
