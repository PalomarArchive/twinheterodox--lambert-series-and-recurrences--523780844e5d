module
public import FixedShifts.Radius

@[expose] public section
noncomputable section
namespace FixedShifts.Screen
open PrimeWords.Screen CoprimeSums.Sieve Finset

variable {s h X W : ℕ} {P : ℕ → Finset ℕ}

def pool (s h X W : ℕ) (P : ℕ → Finset ℕ) :=
  Pool (avoid (banned s h P)) (sites h W) X W 0

def loss (s h : ℕ) := 4*(s*h*(4*(2*h)))

theorem pool_size (hs : 1 ≤ s) (lo : span s h ≤ X) (size : ∀ k, 0 < k → #(P k) ≤ s)
    (hw : 0 < W) (hwx : W ≤ X) :
    X^4 ≤ 2 * #(pool s h X W P) * W * 2^loss s h := by
  let B := avoid (banned s h P)
  let S := sites h W
  have plan : Plan B S X := screened_at hs lo size
  have mass := CoprimeSums.reciprocal_bands (2*h) 2 (by decide) S
    (fun _ hi _ hj hne => (Nat.coprime_primes (plan.prime _ hi) (plan.prime _ hj)).mpr hne)
    (by intro p hp; rw [pow_mul 2 2 h]; exact (site_iff.mp hp).1)
  have bound : ∑ i ∈ S, p id B i ≤ (↑(s*h*(4*(2*h)) : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ i ∈ S, ((s*h:ℕ):ℝ) * (1/i) := by
        refine sum_le_sum fun i _ => ?_
        have nc : #(B i) ≤ s*h := card_image_le.trans
          (index_limit (fun k hk => (mem_Icc.mp (mem_filter.mp hk).1).2) size)
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr nc) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum,Nat.cast_mul (s*h)]
        push_cast at *
        gcongr
  have uv := plan.val.product.trans (mul_le_mul_of_nonneg_left
    (upper_product bound) plan.val.bounds.1.le)
  have btm := (plan.bound S (by rfl) W 0 hw
    (hwx.trans (Nat.le_self_pow (by decide : 3 ≠ 0) X)) (site_free _ _)).1
  let R := C id B S (X^4) W 0
  have a : (X:ℝ)^4 / W * V id B S ≤ 2 * R := by unfold R; linarith
  have b : (X:ℝ)^4 ≤ 2 * R * W * 2^loss s h := by
    calc
      _ ≤ (X:ℝ)^4 * (V id B S * 2^loss s h) := le_mul_of_one_le_right (by positivity) uv
      _ = ((X:ℝ)^4 / W * V id B S) * W * 2^loss s h := by field_simp
      _ ≤ _ := by gcongr
  change (X:ℝ)^4 ≤ 2 * (#(pool s h X W P):ℝ) * W * 2^loss s h at b
  exact_mod_cast b

theorem pool_small (hs : 1 ≤ s) (lo : span s h ≤ X) (size : ∀ k, 0 < k → #(P k) ≤ s)
    (hw : 0 < W) (hwx : W ≤ X) :
    4 * #(pool s h X W P) ≤ #(pool s h (2*X) W P) := by
  let B := avoid (banned s h P)
  let S := sites h W
  have top := ((screened_at (W:=W) hs lo size).bound S (by rfl) W 0 hw
    (hwx.trans (Nat.le_self_pow (by decide : 3 ≠ 0) X)) (site_free _ _)).2
  have btm := ((screened_at (W:=W) hs (show span s h ≤ 2*X by omega) size).bound S
    (by rfl) W 0 hw ((show W ≤ 2*X by omega).trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) _)) (site_free _ _)).1
  have aux : 4 * C id B S (X^4) W 0 ≤ C id B S ((2*X)^4) W 0 := by
    push_cast at btm
    unfold B
    simp only [div_eq_mul_inv] at top btm
    linarith
  change 4 * (#(pool s h X W P):ℝ) ≤ (#(pool s h (2*X) W P):ℝ) at aux
  exact_mod_cast aux

end FixedShifts.Screen
