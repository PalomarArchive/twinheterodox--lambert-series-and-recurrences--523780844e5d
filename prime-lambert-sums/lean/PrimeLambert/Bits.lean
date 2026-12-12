module

public import PrimeLambert.Series

@[expose] public section
noncomputable section
namespace PrimeLambert
open Finset


def bit (p m : ℕ) : ℝ := if p ∈ m.primeFactors then bin m else 0

theorem bit_nonneg (p m : ℕ) : 0 ≤ bit p m := by
  unfold bit bin; split <;> positivity

theorem bit_sum (p : ℕ) : ∑' m, bit p m = kernel p := by
  by_cases hp : p.Prime
  · let g := fun k : ℕ => p * (k+1)
    have hi : Function.Injective g := fun _ _ h =>
      Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hp.pos h)
    have hs : Function.support (bit p) ⊆ Set.range g := by
      intro m hm
      have h : p ∈ m.primeFactors := by
        by_contra hv; exact hm (ite_eq_right hv)
      obtain ⟨k,rfl⟩ := Nat.dvd_of_mem_primeFactors h
      cases k with
      | zero => simp at h
      | succ k => exact ⟨k,rfl⟩
    have ht : ∀ k, bit p (g k) = ((1/2:ℝ)^p)^k * (1/2:ℝ)^p := by
      intro k
      have hm : p ∈ (g k).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right _ _, mul_ne_zero hp.ne_zero (by omega)⟩
      rw [bit, ite_eq_left hm, bin]
      simp only [g, pow_mul, pow_succ]
    rw [← hi.tsum_eq hs, funext ht, tsum_mul_right,
      tsum_geometric_of_lt_one (by positivity) (pow_lt_one₀ (by norm_num) (by norm_num) hp.ne_zero),
      kernel, ite_eq_left hp, one_div_pow]
    have h : (2:ℝ)^p > 1 := one_lt_pow₀ (by norm_num) hp.ne_zero
    field_simp
  · simp [bit, kernel, Nat.mem_primeFactors, hp]

theorem bit_product : Summable (Function.uncurry bit) := by
  refine (summable_prod_of_nonneg (fun x => bit_nonneg x.1 x.2)).mpr ⟨?_, ?_⟩
  · intro p
    refine .of_nonneg_of_le (bit_nonneg p) ?_ summable_geometric_two
    intro m; unfold bit bin; split <;> first | exact le_rfl | positivity
  · simpa only [Function.uncurry_apply_pair, bit_sum] using kernel_summable

theorem weighted_product (w : ℕ → ℤ) (J : ℝ) (hw : ∀ p, |(w p : ℝ)| ≤ J) :
    Summable (Function.uncurry fun p m => (w p : ℝ) * bit p m) := by
  refine Summable.of_norm_bounded (g := fun x => J * Function.uncurry bit x)
    (bit_product.mul_left J) ?_
  rintro ⟨p,m⟩
  simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (bit_nonneg p m)]
  exact mul_le_mul_of_nonneg_right (hw p) (bit_nonneg p m)

theorem column (w : ℕ → ℤ) (m : ℕ) :
    ∑' p, (w p : ℝ) * bit p m = (digit w m : ℝ) * bin m := by
  rw [tsum_eq_sum (s := m.primeFactors) (fun p hp => by simp only [bit, ite_eq_right hp, mul_zero]),
    digit, Int.cast_sum, sum_mul]
  exact sum_congr rfl fun p hp => by rw [bit, ite_eq_left hp]

theorem expansion (w : ℕ → ℤ) (J : ℝ) (hw : ∀ p, |(w p : ℝ)| ≤ J) :
    series (fun p => (w p : ℝ)) = ∑' m, (digit w m : ℝ) * bin m := by
  simpa only [series, column, tsum_mul_left, bit_sum] using (weighted_product w J hw).tsum_comm.symm

end PrimeLambert
