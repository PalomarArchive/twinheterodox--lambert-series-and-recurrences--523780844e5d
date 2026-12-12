module

public import PrimePowersLambert.Progression
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

theorem prime_product (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) (N : ℕ) :
    ∏ p ∈ S, p^(N/p) ≤ N^N := by
  apply le_trans _ (Nat.factorial_le_pow N)
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  apply prod_dvd_of_isRelPrime
  · intro i hi j hj h d hd he
    have hc := ((Nat.coprime_primes (hs i hi) (hs j hj)).mpr h).pow (N/i) (N/j)
    exact isUnit_iff_dvd_one.mpr (hc.gcd_eq_one ▸ Nat.dvd_gcd hd he)
  intro p hp
  rw [(hs p hp).pow_dvd_iff_le_factorization (Nat.factorial_pos N).ne',
    Nat.factorization_factorial (hs p hp) (show Nat.log p N < Nat.log p N + 2 by omega)]
  simpa using single_le_sum (f := fun j => N / p ^ j) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Ico 1 (Nat.log p N+2) from mem_Ico.mpr ⟨by decide,by omega⟩)

theorem band (S : Finset ℕ) (H : ℕ) (hh : 0 < H)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ 2^H ≤ p ∧ p ≤ 2^(2*H)) :
    ∑ p ∈ S, (1:ℝ)/p ≤ 4 := by
  let N := 2^(2*H)
  have hn : 0 < N := by unfold N; positivity
  have ht : 2^(H*(∑ p ∈ S, N/p)) ≤ 2^(H*(2*N)) := by
    calc
      _ = ∏ p ∈ S, (2^H)^(N/p) := by rw [pow_mul,← prod_pow_eq_pow_sum]
      _ ≤ ∏ p ∈ S, p^(N/p) := prod_le_prod (fun p hp =>
        Nat.pow_le_pow_left (hs p hp).2.1 _)
      _ ≤ N^N := prime_product S (fun p hp => (hs p hp).1) _
      _ = _ := by
        rw [show H*(2*N) = (2*H)*N by ring,pow_mul]
  have hsum : ∑ p ∈ S, N/p ≤ 2*N :=
    Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ht) hh
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < N)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, 2*((N/p:ℕ):ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpr,_,hl⟩ := hs p hp
      have h₁ : p ≤ N := hl
      have h₂ : N/p ≥ 1 := (Nat.le_div_iff_mul_le hpr.pos).mpr (by simpa)
      have h₃ : N ≤ (2*(N/p))*p := by
        have h₄ := Nat.lt_mul_div_succ N hpr.pos
        rw [mul_comm]
        exact h₄.le.trans (Nat.mul_le_mul_left _ (by omega))
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by exact_mod_cast hpr.pos : (0:ℝ) < p)]
      exact_mod_cast h₃
    _ ≤ _ := by
      rw [← mul_sum,← Nat.cast_sum]
      exact_mod_cast (by omega : 2*(∑ p ∈ S, N/p) ≤ N*4)

theorem reciprocal_bound (t : ℕ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ 2^(2^t)) :
    ∑ p ∈ S, (1:ℝ)/p ≤ 1+4*t := by
  induction t generalizing S with
  | zero =>
    have h : S ⊆ {2} := by
      intro i hi;rw [mem_singleton]
      exact le_antisymm (by simpa using (hs i hi).2) (hs i hi).1.two_le
    have h₁ := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1:ℝ)/p) h
      (fun _ _ _ => by positivity)
    norm_num at h₁ ⊢
    linarith
  | succ t ih =>
    rw [← sum_filter_add_sum_filter_not S (fun p => p ≤ 2^(2^t))]
    have h := ih _ (fun p hp => ⟨(hs p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)
    have h' := band (S.filter (fun p => ¬p ≤ 2^(2^t))) (2^t) (by positivity) (by
      intro p hp
      obtain ⟨hu,hl⟩ := mem_filter.mp hp
      rw [← pow_succ']
      exact ⟨(hs p hu).1,(not_le.mp hl).le,(hs p hu).2⟩)
    push_cast;linarith

end PrimePowersLambert
