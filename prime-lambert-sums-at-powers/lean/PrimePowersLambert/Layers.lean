module

public import PrimePowersLambert.Deletion

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

theorem mean_sum_bound {ι : Type} (n : ℕ) (S : Finset ι) (f : ι → ℕ → ℝ) (B : ι → ℝ)
    (h : ∀ t ∈ S, mean n (fun j => |f t j|) ≤ B t) :
    mean n (fun j => |∑ t ∈ S, f t j|) ≤ ∑ t ∈ S, B t := by
  apply le_trans (mean_le n (f := fun j => |∑ t ∈ S, f t j|)
    (g := fun j => ∑ t ∈ S, |f t j|) (fun _ _ => abs_sum_le_sum_abs ..))
  apply le_trans _ (sum_le_sum h)
  simp only [mean,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem layer_tail {g D A U x R S} (h : Plan g D A U x S) (hr : 10 ≤ R)
    {J c} (hc : Regular D J c) (r : ℝ) (hr₀ : 0 < r) (k : ℕ) :
    mean (R^16) (fun j => |layer S A U x R r c j k|) ≤
      (12:ℝ)^g * ((2*∑ p ∈ primes c U R, (1:ℝ)/p)*J*r^k) := by
  let B := (2*∑ p ∈ primes c U R, (1:ℝ)/p)*J*r^k
  have hz : (12:ℝ)^g * B = ∑ _t ∈ S, B := by
    rw [sum_const,nsmul_eq_mul,h.1,Nat.cast_pow];norm_num
  rw [hz]
  apply mean_sum_bound _ _ (fun t j => piece t A U x R r c j k)
  intro t ht
  let y := x+U^2*R^16+shift A (t,k)
  have he : ∀ j, place x U R j + shift A (t,k) = y+U^2*j :=
    fun j => by unfold y place;ring
  calc
    _ ≤ mean (R^16) (fun j => counts c U R (y+U^2*j)*J*r^k) := by
      apply mean_le
      intro j _
      rw [piece,he,abs_mul,abs_mul,show |(t.2.2:ℝ)| = 1 by exact_mod_cast (h.2.1 t ht).2,
        one_mul,abs_of_pos (pow_pos hr₀ _)]
      exact mul_le_mul_of_nonneg_right (bound_retained hc _ _ _ _) (by positivity)
    _ ≤ B := by
      rw [mean_mul',mean_mul']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (expected_hits c U R y hr)
        hc.2.1.le) (by positivity)

theorem truncation (g A U x R : ℕ) (S : Finset (ℕ × ℕ × ℤ)) (r : ℝ) (c : ℕ → ℕ → ℤ)
    (j : ℕ) :
    total (primes c U R) (block g A S r c (x+U^2*R^16) (U^2)) j =
    ∑ k ∈ Ioc (4*g) (16*g), layer S A U x R r c j k := by
  unfold total block localSum slots
  simp_rw [sum_product_right]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm,layer]
  apply sum_congr rfl
  intro t _
  rw [piece,retained,mul_sum,sum_mul]
  apply sum_congr rfl
  intro p _
  simp only [place,weight]
  by_cases h : p ∣ x + U^2 * R^16 + U^2 * j + shift A (t,k) <;> simp [h]

end PrimePowersLambert
