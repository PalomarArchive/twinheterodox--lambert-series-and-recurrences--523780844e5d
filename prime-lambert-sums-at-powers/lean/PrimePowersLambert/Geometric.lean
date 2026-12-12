module

public import PrimePowersLambert.Layers

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

theorem telescope (a b : ℕ) (f g : ℕ → ℝ) (h : ∀ i, f (i+1) + g (i+1) ≤ g i)
    (hn : ∀ i, 0 ≤ g i) : ∑ k ∈ Ioc a b, f k ≤ g a := by
  rcases le_or_gt a b with h₁|h₁
  · have he : ∑ k ∈ Ioc a b, f k + g b ≤ g a := by
      induction b, h₁ using Nat.le_induction with
      | base => simp
      | succ b h₁ ih =>
        rw [sum_Ioc_succ_top h₁]
        linarith [h b]
    linarith [hn b]
  rw [Ioc_eq_empty_of_le h₁.le,sum_empty];exact hn a

theorem geometric (a b : ℕ) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/2) :
    ∑ k ∈ Ioc a b, r^k ≤ r^a ∧
    ∑ k ∈ Ioc a b, (20+(k:ℝ))*r^k ≤ (22+(a:ℝ))*r^a := by
  constructor
  · apply telescope a b _ (fun i => r^i) _ (fun _ => by positivity)
    intro i;rw [pow_succ];nlinarith [pow_pos hr i]
  apply telescope a b _ (fun i => (22+(i:ℝ))*r^i) _ (fun _ => by positivity)
  intro i;rw [pow_succ',← add_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast
  nlinarith [show (0:ℝ) ≤ i by positivity]

theorem mean_triangle (n : ℕ) (f g : ℕ → ℝ) :
    mean n (fun i => |f i + g i|) ≤ mean n (fun i => |f i|) + mean n (fun i => |g i|) := by
  rw [← mean_add]
  exact mean_le _ (fun _ _ => abs_add_le ..)

theorem error_sum {g D A U x R S} (h : Plan g D A U x S)
    (hu : U < R) (hl : 16*g < R) (hR : 10 ≤ R) {J c} (hc : Regular D J c)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/2)
    (ha : r^(12*g) * (∑ p ∈ primes c U R, (1:ℝ)/p) ≤ 1)
    (n : ℕ) (hn : 16*g ≤ n) :
    mean (R^16) (fun j => |(∑ k ∈ Ioc (4*g) n, signed S A U x R r c j k) -
      ∑ k ∈ Ioc (4*g) (16*g), layer S A U x R r c j k|) ≤
    (12:ℝ)^g * J * (24+4*g)*r^(4*g) := by
  let f := signed S A U x R r c
  let l := layer S A U x R r c
  let M := ∑ p ∈ primes c U R, (1:ℝ)/p
  have hJ := hc.2.1
  have h₁ : mean (R^16) (fun j => |∑ k ∈ Ioc (4*g) n, (f j k-l j k)|) ≤
      (12:ℝ)^g*J*((22+4*g)*r^(4*g)) := by
    apply le_trans (mean_sum_bound _ _ (fun k j => f j k-l j k) _
      (fun k hk => layer_difference h hu hl hR hc r hr k (mem_Ioc.mp hk).1))
    have hh := (geometric (4*g) n r hr hr').2
    push_cast at hh
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (12:ℝ)^g*J))
    rw [mul_sum];exact sum_le_sum (fun _ _ => by apply le_of_eq;ring)
  have h₂ : mean (R^16) (fun j => |∑ k ∈ Ioc (16*g) n, l j k|) ≤
      (12:ℝ)^g*(2*J)*r^(4*g) := by
    apply le_trans (mean_sum_bound _ _ (fun k j => l j k) _
      (fun k _ => layer_tail h hR hc r hr k))
    have hpos : 0 ≤ M := sum_nonneg (fun _ _ => by positivity)
    have hh : M*(∑ k ∈ Ioc (16*g) n, r^k) ≤ r^(4*g) := by
      apply le_trans (mul_le_mul_of_nonneg_left (geometric _ _ r hr hr').1 hpos)
      rw [show 16*g=12*g+4*g by omega,pow_add,← mul_assoc,mul_comm M]
      exact mul_le_of_le_one_left (by positivity) ha
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (12:ℝ)^g*(2*J)))
    rw [mul_sum _ _ M,mul_sum _ _ ((12:ℝ)^g*(2*J))]
    apply sum_le_sum;intro i _
    unfold M;apply le_of_eq;ring
  have he : ∀ j, (∑ k ∈ Ioc (4*g) n, f j k) - (∑ k ∈ Ioc (4*g) (16*g), l j k) =
      (∑ k ∈ Ioc (4*g) n, (f j k-l j k)) + ∑ k ∈ Ioc (16*g) n, l j k := by
    intro j
    have hh := sum_Ico_consecutive (l j) (show 4*g+1 ≤ 16*g+1 by omega)
      (show 16*g+1 ≤ n+1 by omega)
    simp only [Ico_add_one_add_one_eq_Ioc] at hh
    rw [sum_sub_distrib,← hh];ring
  change mean _ (fun j => |(∑ k ∈ Ioc (4*g) n, f j k) - ∑ k ∈ Ioc (4*g) (16*g), l j k|) ≤ _
  simp_rw [he]
  apply (mean_triangle ..).trans
  linarith

end PrimePowersLambert
