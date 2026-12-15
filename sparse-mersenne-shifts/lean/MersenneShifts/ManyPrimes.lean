module
public import MersenneShifts.Choices
public import Mathlib.NumberTheory.Primorial
@[expose] public section
open Finset
noncomputable section
namespace MersenneShifts.Stages.Binary

def candidates (n : ℕ) := (range (2*n+1)).filter fun p => Nat.Prime p ∧ n < p

/-- A central binomial estimate with a bounded exceptional set in (n,2n].
We use the prime factor estimates from Mathlib.NumberTheory.Bertrand. -/
theorem binom_bound {n : ℕ} (hn : 4 ≤ n) (hc : (candidates n).card ≤ 600) :
    n.centralBinom ≤ (2*n)^((2*n).sqrt+601)*4^(2*n/3) := by
  let s := range (2*n+1)
  let bad := range ((2*n).sqrt+1) ∪ candidates n
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have hsmall : (∏ p ∈ s with p ∈ bad, f p) ≤ (2*n)^((2*n).sqrt+601) := by
    have h1 : (s.filter (· ∈ bad)).card ≤ bad.card := card_le_card (fun _ hp => (mem_filter.mp hp).2)
    have h2 : bad.card ≤ (2*n).sqrt + 601 := by
      apply (card_union_le _ _).trans
      rw [card_range]
      omega
    have he : ∀ p ∈ s.filter (· ∈ bad), f p ≤ 2*n :=
      fun _ _ => Nat.pow_factorization_choose_le (by omega)
    apply (Finset.prod_le_prod he).trans
    rw [prod_const]
    exact Nat.pow_le_pow_right (by omega) (h1.trans h2)
  let q (p : ℕ) := Nat.Prime p ∧ p ≤ 2*n/3
  have hlarge : (∏ p ∈ s with p ∉ bad, f p) ≤ 4^(2*n/3) := by
    let z := s.filter (· ∉ bad)
    have eq : ∏ p ∈ z.filter q, f p = ∏ p ∈ z, f p := by
      apply prod_filter_of_ne
      intro p hp hne
      have hp' : Nat.Prime p := by
        by_contra h
        exact hne (by simp [f,Nat.factorization_eq_zero_of_not_prime _ h])
      obtain ⟨hs,hb⟩ := mem_filter.mp hp
      have hp2 : p ≤ n := le_of_not_gt (fun h => hb (mem_union.mpr (.inr (mem_filter.mpr ⟨hs,hp',h⟩))))
      refine ⟨hp',?_⟩
      by_contra! h
      exact hne (by simp [f,Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
        (by omega : 2 < n) hp2 (by omega)])
    rw [← eq]
    apply le_trans _ (primorial_le_four_pow (2*n/3))
    apply le_trans (b:=∏ p ∈ z.filter q, p)
    · apply Finset.prod_le_prod
      intro p hp
      obtain ⟨hp,ht, _⟩ := mem_filter.mp hp
      have hl : (2*n).sqrt < p := by
        have hh : p ∉ range ((2*n).sqrt+1) := fun h => (mem_filter.mp hp).2 (mem_union.mpr (.inl h))
        rw [mem_range] at hh; omega
      exact (Nat.pow_le_pow_right ht.pos (Nat.factorization_choose_le_one
        (k:=n) (Nat.sqrt_lt'.mp hl))).trans (pow_one p).le
    · apply prod_le_prod_of_subset_of_one_le
      · intro p hp
        obtain ⟨_,hp',hp''⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp'⟩
      · exact fun p hp _ => (mem_filter.mp hp).2.pos
  rw [← Nat.prod_pow_factorization_centralBinom,← prod_filter_mul_prod_filter_not s (· ∈ bad) f]
  exact Nat.mul_le_mul hsmall hlarge

theorem fourth_pow {m : ℕ} (h : 16 ≤ m) : m^4 ≤ 2^m := by
  induction m,h using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h := Nat.pow_le_pow_left (by omega : 8*(m+1) ≤ 9*m) 4
    rw [mul_pow,mul_pow] at h
    rw [pow_succ _ m]
    omega

theorem many {n : ℕ} (hn : 2^256 ≤ n) : 600 < (candidates n).card := by
  have h4 : 4 ≤ n := le_trans (by decide) hn
  let m := Nat.log 2 n
  let d := (2*n).sqrt
  have hm : 256 ≤ m := Nat.le_log_of_pow_le (by decide) hn
  have hd : 16*(m+2) ≤ d := by
    apply Nat.le_sqrt.mpr
    have h := (fourth_pow (show 16 ≤ m by omega)).trans (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
    have hs : 16*(m+2) ≤ m^2 := by nlinarith
    apply (Nat.mul_self_le_mul_self hs).trans
    rw [← pow_add]
    exact h.trans (by omega)
  have h1 : 2*((m+2)*(d+602))+4*(2*n/3) ≤ 4*n := by
    have h := Nat.mul_le_mul hd (show d+602 ≤ 2*d by omega)
    have hh : d*d ≤ 2*n := Nat.sqrt_le _
    rw [mul_assoc,mul_left_comm d 2] at h
    omega
  have he : (2*n)^(d+602)*4^(2*n/3) ≤ 4^n := by
    have hi : 2*n ≤ 2^(m+2) := by
      have he : n < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) n
      rw [pow_succ' _ (m+1)]
      omega
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi (d+602))).trans
    rw [← pow_mul,show (4:ℕ) = 2^2 by rfl,← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! hc
  have hb := Nat.four_pow_lt_mul_centralBinom n h4
  apply hb.not_ge
  apply (Nat.mul_le_mul (by omega : n ≤ 2*n) (binom_bound h4 hc)).trans
  rw [← mul_assoc,← pow_succ']
  exact he

end MersenneShifts.Stages.Binary
