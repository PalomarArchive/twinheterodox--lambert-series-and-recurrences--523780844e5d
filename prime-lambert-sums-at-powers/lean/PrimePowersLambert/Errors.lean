module

public import PrimePowersLambert.Signed

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def counts (c : ℕ → ℕ → ℤ) (U R n : ℕ) : ℝ :=
  ∑ p ∈ primes c U R, if p ∣ n then (1:ℝ) else 0

def retained (c : ℕ → ℕ → ℤ) (U R n k : ℕ) : ℝ :=
  ∑ p ∈ primes c U R, if p ∣ n then (c p k:ℝ) else 0

theorem large_count (n R k : ℕ) (hn : 0 < n) (hr : 1 < R) (h : n ≤ R^k) :
    (n.primeFactors.filter (fun p => R < p)).card ≤ k := by
  let T := n.primeFactors.filter (fun p => R < p)
  apply (Nat.pow_le_pow_iff_right hr).mp
  calc
    _ = ∏ _p ∈ T, R := (prod_const ..).symm
    _ ≤ ∏ p ∈ T, p := prod_le_prod fun p hp => (mem_filter.mp hp).2.le
    _ ≤ n := Nat.le_of_dvd hn ((prod_dvd_prod_of_subset T n.primeFactors (fun p => p) (filter_subset ..)).trans
      (Nat.prod_primeFactors_dvd n))
    _ ≤ _ := h

theorem remove_large {D J c} (hc : Regular D J c) (U R n k : ℕ)
    (hn : 0 < n) (hr : 1 < R) (h : n ≤ R^(20+k)) :
    |(free U c n k:ℝ) - retained c U R n k| ≤ (20+k)*J := by
  classical
  let T := n.primeFactors.filter (fun p => ¬p ∣ U)
  have h₁ : (∑ p ∈ T with ¬R < p, (c p k:ℝ)) = retained c U R n k := by
    let L := T.filter (fun p => ¬R < p)
    have he : L.filter (active c) = (primes c U R).filter (· ∣ n) := by
      ext p
      simp only [L,T,mem_filter,primes_iff,Nat.mem_primeFactors,not_lt]
      exact ⟨fun ⟨⟨⟨⟨_,h₁,_⟩,h₂⟩,h₃⟩,h₄⟩ => ⟨⟨h₄,h₂,h₃⟩,h₁⟩,
        fun ⟨⟨h₁,h₂,h₃⟩,h₄⟩ => ⟨⟨⟨⟨h₁.1,h₄,hn.ne'⟩,h₂⟩,h₃⟩,h₁⟩⟩
    rw [retained,← sum_filter,← he]
    symm
    apply sum_subset (filter_subset ..)
    intro p hp he'
    have hp' := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1
    by_contra hh
    exact he' (mem_filter.mpr ⟨hp,hp',k,by intro hz;rw [hz,Int.cast_zero] at hh;contradiction⟩)
  have h₂ : (T.filter (fun p => R < p)).card ≤ 20+k := by
    apply le_trans _ (large_count n R _ hn hr h)
    exact card_le_card (filter_subset_filter _ (filter_subset ..))
  rw [free,Int.cast_sum,← sum_filter_add_sum_filter_not T (fun p => R < p),h₁,add_sub_cancel_right]
  exact (linear_bound D J c hc _ k).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast h₂) hc.2.1.le)

theorem bound_retained {D J c} (hc : Regular D J c) (U R n k : ℕ) :
    |retained c U R n k| ≤ counts c U R n * J := by
  rw [retained,counts,sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro p _
  split
  · rw [one_mul];exact hc.2.2.1 p k
  simp

theorem expected_hits (c : ℕ → ℕ → ℤ) (U R x : ℕ) (hr : 10 ≤ R) :
    mean (R^16) (fun j => counts c U R (x+U^2*j)) ≤ 2*∑ p ∈ primes c U R, (1:ℝ)/p := by
  unfold counts
  rw [mean_sum _ _ (fun p j => if p ∣ x+U^2*j then (1:ℝ) else 0),mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨h,hp',hl⟩ := (primes_iff ..).mp hp
  let f := fun i : ℕ => if p ∣ x+U^2*i then (1:ℝ) else 0
  have hf : periodic p f := by
    intro i j he
    simp only [f,((he.mul_left (U^2)).add_left x).dvd_iff (dvd_refl _)]
  have hx := split_mean (R^16) p 1 f (fun _ => 1) h.1.pos (Nat.coprime_one_right _) hf
    (fun _ _ _ => rfl) (fun i => by unfold f;split <;> norm_num) (fun i => by norm_num)
  have hp₀ := h.1.pos
  have hn : 0 < R := by omega
  have ht : mean p f = 1/p :=
    weight_mean _ _ _ _ hp₀ ((h.1.coprime_iff_not_dvd.mpr hp').pow_right _)
  simp only [mean_const (pow_pos hn 16),mul_one,ht,Nat.cast_one,Nat.cast_pow] at hx
  have hu : 2*(p:ℝ)/(R:ℝ)^16 ≤ 1/p := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (show 2*p*p ≤ R^16 by
      apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 2 ≤ R) hl) hl)
      rw [← sq,← pow_succ]
      exact Nat.pow_le_pow_right hn (by decide))
  change mean _ f ≤ _
  linarith [(abs_le.mp hx).2]

end PrimePowersLambert
