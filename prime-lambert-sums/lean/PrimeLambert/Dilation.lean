module

public import PrimeLambert.Tails

@[expose] public section
noncomputable section
namespace PrimeLambert
open Finset


theorem binary_sum : Summable (fun k => bin (k+1)) :=
  (summable_nat_add_iff 1).mpr summable_geometric_two

theorem binary_one : (∑' k, bin (k+1)) = 1 := by
  simp only [bin, pow_succ, tsum_mul_right, tsum_geometric_two]
  norm_num

theorem dilation (w : ℕ → ℤ) (J : ℝ) (hw : ∀ p, |(w p : ℝ)| ≤ J)
    (p n : ℕ) (hp : p.Prime) :
    dilated w p n + (w p : ℝ) * squares p n = tails w n + w p := by
  let e := fun k => if p^2 ∣ p*(n+(k+1)) then bin (k+1) else 0
  have he : Summable e := by
    refine .of_nonneg_of_le ?_ ?_ binary_sum
    · intro k; unfold e bin; split <;> positivity
    · intro k; unfold e bin; split <;> first | exact le_rfl | positivity
  have h : (fun k => (digit w (p*(n+(k+1))) : ℝ) * bin (k+1)) =
      fun k => (digit w (n+(k+1)) : ℝ) * bin (k+1) + (w p : ℝ) * bin (k+1)
        - (w p : ℝ) * e k := by
    funext k; rw [digit_prime w p _ hp (by omega)]
    unfold e; split <;> push_cast <;> ring
  have ht := tails_sum w J hw n
  have hb := binary_sum.mul_left (w p : ℝ)
  rw [dilated, h, (ht.add hb).tsum_sub (he.mul_left _), ht.tsum_add hb, tsum_mul_left,
    binary_one, tsum_mul_left, mul_one]
  unfold e squares tails; ring

theorem integer_cube (w : ℕ → ℤ) (J : ℝ) (hw : ∀ p, |(w p : ℝ)| ≤ J)
    (hs : Integral (series (fun p => (w p : ℝ)))) (V : Finset ℕ) (σ : ℕ → ℤ)
    (p t : ℕ → ℕ) (hp : ∀ i ∈ V, (p i).Prime) :
    Integral (full V σ w p t + penalty V σ w p t) := by
  choose z hz using (fun i => integral_tails w J hw hs (t i))
  use ∑ i ∈ V, σ i * (z i + w (p i))
  rw [full, penalty, ← sum_add_distrib, Int.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_add, dilation w J hw _ _ (hp i hi), hz i, Int.cast_mul, Int.cast_add]

end PrimeLambert
