module

public import PrimePairs.Dense

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset
open scoped Classical

variable {E : Set ℕ}

/-- The bound needed from divergence is much weaker than a density estimate. -/
theorem shells (h : ¬ Summable (E.indicator (fun j => (1:ℝ)/j))) (Y : ℕ → ℕ)
    (hy : ∀ k, k < Y k) (hY : Monotone Y) (n : ℕ) :
    ∃ k ≥ n, Y k ≤ ((Iic (Y (k+1))).filter (· ∈ E)).card * 2^k := by
  by_contra! hn
  let f := E.indicator (fun j => (1:ℝ)/j)
  let F := fun k => (Iic (Y k)).filter (· ∈ E)
  let u := fun k => ∑ j ∈ F k, f j
  have hstep (k) (hk : n ≤ k) : u (k+1) ≤ u k + 1/2^k := by
    have hs : F k ⊆ F (k+1) := filter_subset_filter _ (Iic_subset_Iic.mpr (hY (by omega)))
    have he : (∑ j ∈ F (k+1) \ F k, f j) ≤ 1/2^k := by
      have hp : 0 < (Y k:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (hy k)
      refine (sum_le_card_nsmul _ _ (1/(Y k:ℝ)) ?_).trans ?_
      · intro j hj
        obtain ⟨hj',hn'⟩ := mem_sdiff.mp hj
        have hjE := (mem_filter.mp hj').2
        have hjk : Y k ≤ j := le_of_not_gt fun he =>
          hn' (mem_filter.mpr ⟨mem_Iic.mpr he.le,hjE⟩)
        rw [show f j = 1/(j:ℝ) from Set.indicator_of_mem hjE _]
        exact one_div_le_one_div_of_le hp (by exact_mod_cast hjk)
      rw [nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_div_iff₀ hp (by positivity),one_mul]
      exact_mod_cast ((Nat.mul_le_mul_right _ (card_le_card sdiff_subset)).trans (hn k hk).le)
    exact (sum_sdiff hs (f:=f)).symm.le.trans (by unfold u;linarith)
  have hb (k) (hk : n ≤ k) : u k + 2/2^k ≤ u n + 2 := by
    induction k, hk using Nat.le_induction with
    | base => exact add_le_add le_rfl (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
    | succ k hk ih =>
      rw [pow_succ,show (2:ℝ)/(2^k*2)=1/2^k by field_simp]
      linarith [hstep k hk,show (2:ℝ)/2^k=1/2^k+1/2^k by ring]
  have hf : 0 ≤ f := by
    intro i
    change 0 ≤ f i
    simp only [f,Set.indicator]
    split <;> positivity
  apply h
  apply summable_of_sum_le (c:=u n+2) hf
  intro A
  let k := n + A.sup id
  have hs : A.filter (· ∈ E) ⊆ F k := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have ht : i ≤ A.sup id := le_sup (f:=id) hi
    exact mem_filter.mpr ⟨mem_Iic.mpr (le_trans (show i ≤ k by unfold k;omega) (hy k).le),he⟩
  have ht : ∑ i ∈ A, f i = ∑ i ∈ A.filter (· ∈ E), f i := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ E <;> simp [hi,f]
  rw [ht]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hf i)).trans
    ((le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 2/2^k)).trans (hb k (Nat.le_add_right ..)))

def scale (k : ℕ) := 2^(k^7)

theorem populous (h : ¬ Summable (E.indicator (fun j => (1:ℝ)/j))) (n : ℕ) :
    ∃ k ≥ n, scale k ^ 78 ≤ ((Iic (2^scale k)).filter (· ∈ E)).card := by
  obtain ⟨t,ht⟩ := PrimeProducts.polynomial_nat 7 (78*2^7+1)
  have hl (k : ℕ) : k ≤ k^7 := Nat.le_self_pow (by decide) _
  have hk (k) : k < scale k := lt_of_le_of_lt (hl k) Nat.lt_two_pow_self
  obtain ⟨k,hk',hc⟩ := shells h (fun k => 2^scale k) (fun k => (hk k).trans Nat.lt_two_pow_self)
    (fun _ _ h => Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left h _))) (n+t+1)
  have hu : (k+1)^7*78+k ≤ scale k := by
    have hm := Nat.pow_le_pow_left (show k+1 ≤ 2*k by omega) 7
    rw [mul_pow] at hm
    exact le_trans (by linarith [hl k] : _ ≤ (78*2^7+1)*k^7)
      ((ht k (by omega)).trans (Nat.pow_le_pow_right (by decide) (hl k)))
  refine ⟨k+1,by omega,le_of_mul_le_mul_right (le_trans ?_ hc) (by positivity : 0 < 2^k)⟩
  unfold scale
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) hu

end PrimePairs
