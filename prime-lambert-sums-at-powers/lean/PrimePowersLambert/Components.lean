module

public import PrimePowersLambert.Rays

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def entry (r : ℝ) (c : ℕ → ℕ → ℤ) (n i p : ℕ) : ℝ :=
  if p ∈ (n+(i+1)).primeFactors then (c p (n+(i+1)):ℝ)*r^(i+1) else 0

def component (r : ℝ) (c : ℕ → ℕ → ℤ) (n p : ℕ) : ℝ :=
  ∑' i, entry r c n i p

theorem entries (D : ℕ) (r J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    Summable (Function.uncurry (entry r c n)) := by
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  constructor
  · intro i
    apply summable_of_ne_finset_zero (s := (n+(i+1)).primeFactors)
    intro p hp; simp [entry,hp]
  have h₁ := ((summable_geometric_of_lt_one hr.le hr').mul_left (n:ℝ)).add
    (hasSum_coe_mul_geometric_of_norm_lt_one
      (by rwa [Real.norm_eq_abs,abs_of_pos hr] : ‖r‖ < 1)).summable
  refine Summable.of_nonneg_of_le (fun i => tsum_nonneg (fun _ => norm_nonneg _)) ?_
    ((summable_nat_add_iff 1).mpr (h₁.mul_left J))
  intro i
  rw [tsum_eq_sum (s := (n+(i+1)).primeFactors) (fun p hp => by simp [entry,hp])]
  simp only [Function.uncurry_apply_pair,← add_mul,← mul_assoc,← Nat.cast_add]
  calc
    _ ≤ ∑ _p ∈ (n+(i+1)).primeFactors, J*r^(i+1) := by
      apply sum_le_sum
      intro p hp
      rw [entry,ite_eq_left hp,Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hr _)]
      exact mul_le_mul_of_nonneg_right (hc.2.2.1 ..) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_comm _ J]
      have := hc.2.1
      gcongr;exact factor_count _

theorem expansion (D : ℕ) (r J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    tail r c n = ∑' p, component r c n p := by
  rw [tail,show (∑' p, component r c n p) = _ from (entries D r J c hc hr hr' n).tsum_comm]
  apply tsum_congr
  intro i
  rw [tsum_eq_sum (s := (n+(i+1)).primeFactors) (fun p hp => by simp [entry,hp]),
    digit,Int.cast_sum,sum_mul]
  exact sum_congr rfl fun p hp => by rw [entry,ite_eq_left hp]

theorem entry_bound (D : ℕ) (r J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hr : 0 < r) (n i p : ℕ) : |entry r c n i p| ≤ J * ray r p n i := by
  unfold entry ray
  split
  next h =>
    rw [ite_eq_left (Nat.dvd_of_mem_primeFactors h),abs_mul,abs_of_pos (pow_pos hr _)]
    exact mul_le_mul_of_nonneg_right (hc.2.2.1 ..) (by positivity)
  rw [abs_zero];exact mul_nonneg hc.2.1.le (ray_pos r p n i hr)

theorem absent (c : ℕ → ℕ → ℤ) (r : ℝ) (n p : ℕ) (h : ¬ active c p) :
    component r c n p = 0 := by
  unfold component
  refine (tsum_congr (g := fun _ => (0:ℝ)) ?_).trans tsum_zero
  intro i; unfold entry
  split
  next hp =>
    have he : c p (n+(i+1)) = 0 := by
      by_contra hh;exact h ⟨(Nat.mem_primeFactors.mp hp).1,_,hh⟩
    simp [he]
  rfl

end PrimePowersLambert
