module

public import FormPrimes.Power.Join
public import Mathlib.NumberTheory.MulChar.Lemmas

@[expose] public section
noncomputable section
namespace PowerClasses.Tone
open Finset DirichletCharacter Sieve
open scoped Classical

variable {m n d : ℕ} [NeZero m] [NeZero n]

theorem complete {χ : DC m} (hχ : χ ≠ 1) :
    ∑ k ∈ range m, χ k = 0 := by
  refine Eq.trans ?_ (MulChar.sum_eq_zero_of_ne_one hχ)
  apply sum_bij' (fun (k : ℕ) _ => (k:ZMod m)) (fun (a : ZMod m) _ => a.val)
  · simp
  · exact fun a _ => mem_range.mpr (ZMod.val_lt a)
  · exact fun k hk => ZMod.val_natCast_of_lt (mem_range.mp hk)
  · exact fun a _ => ZMod.natCast_zmod_val a
  · intros; rfl

theorem incomplete {χ : DC m} (hχ : χ ≠ 1) (R : ℕ) :
    ‖∑ k ∈ range R, χ k‖ ≤ (m:ℝ) := by
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    by_cases h : R < m
    · apply (norm_sum_le ..).trans
      refine (sum_le_sum (fun (k : ℕ) _ => DirichletCharacter.norm_le_one χ (k:ZMod m))).trans ?_
      simpa using (show (R:ℝ) ≤ m by exact_mod_cast h.le)
    have hp : 0 < m := NeZero.pos m
    have ht := ih (R-m) (by omega)
    conv_lhs =>
      arg 1
      rw [← Nat.add_sub_of_le (le_of_not_gt h),sum_range_add,complete hχ,zero_add]
    simpa using ht

theorem quiet_dc {χ : DC m} (hχ : χ ≠ 1) (R : ℕ) :
    Quiet R (fun k => χ k) (m:ℝ) := by
  intro d hd
  have h0 : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  by_cases hR : R = 0
  · simp [hR,h0.le]
  let L := (R-1)/d+1
  have he : ∑ k ∈ range R with d ∣ k, χ k =
      χ d * ∑ j ∈ range L, χ j := by
    rw [mul_sum]
    symm
    apply sum_bij' (fun j _ => d*j) (fun k _ => k/d)
    · intro j hj
      have hh := (Nat.le_div_iff_mul_le hd).mp (Nat.le_of_lt_succ (mem_range.mp hj))
      rw [mul_comm] at hh
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),dvd_mul_right ..⟩
    · intro k hk
      have hh := mem_range.mp (mem_filter.mp hk).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · exact fun j _ => Nat.mul_div_cancel_left _ hd
    · exact fun k hk => Nat.mul_div_cancel' (mem_filter.mp hk).2
    · intro _ _; rw [Nat.cast_mul,map_mul]
  rw [he,norm_mul]
  exact (mul_le_mul (DirichletCharacter.norm_le_one _ _) (incomplete hχ L)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)


def atNat (x : Tone) (n : ℕ) := x.χ n

theorem atNat_mul (x : Tone) (a b : ℕ) : x.atNat (a*b) = x.atNat a * x.atNat b := by
  rw [atNat,Nat.cast_mul,map_mul]; rfl

theorem cross (x y : Tone) (h : x ≠ y) (R : ℕ) :
    Quiet R (fun n => x.atNat n * star (y.atNat n)) ((x.level:ℝ)*y.level) := by
  have : NeZero x.level := ⟨x.pos.ne'⟩
  have : NeZero y.level := ⟨y.pos.ne'⟩
  let a := dvd_mul_right x.level y.level
  let b := dvd_mul_left y.level x.level
  have he : x.lift a * (y.lift b)⁻¹ ≠ 1 := by
    intro hi
    exact h ((reduce_lift x a).symm.trans
      ((congrArg reduce (mul_inv_eq_one.mp hi)).trans (reduce_lift y b)))
  have ht : (fun n => x.atNat n * star (y.atNat n)) =
      (fun n : ℕ => (x.lift a * (y.lift b)⁻¹) n) := by
    funext n
    simp only [atNat,MulChar.star_apply',lift,← map_inv]
    exact (apply_pair _ _ _).symm
  rw [ht,← Nat.cast_mul]
  exact quiet_dc he R

end PowerClasses.Tone
