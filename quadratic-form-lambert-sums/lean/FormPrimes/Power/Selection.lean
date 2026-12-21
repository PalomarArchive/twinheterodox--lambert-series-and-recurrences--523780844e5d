module

public import FormPrimes.Power.Readings

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

variable {P E : Finset ℕ} {Z : ℝ} {K n : ℕ}

def marked (P E : Finset ℕ) := E.biUnion fun n => P.filter fun p => p ∣ n

theorem marks {p : ℕ} (hn : n ∈ E) (hp : p ∈ P) (hd : p ∣ n) : p ∈ marked P E :=
  mem_biUnion.mpr ⟨n,hn,mem_filter.mpr ⟨hp,hd⟩⟩

theorem budget_prime (hp : P ⊆ window Z) (hz : 1 < Z)
    (hn : 0 < n) (hu : (n:ℝ) ≤ Z^K) : (P.filter fun p => p ∣ n).card ≤ K := by
  let T := P.filter fun p => p ∣ n
  have ht : T ⊆ n.primeFactors := fun p h => Nat.mem_primeFactors.mpr
    ⟨(inWindow (hp (mem_filter.mp h).1)).1,(mem_filter.mp h).2,hn.ne'⟩
  have hd : (∏ p ∈ T, p) ∣ n :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ ht) (Nat.prod_primeFactors_dvd _)
  apply (pow_le_pow_iff_right₀ hz).mp
  have hh : Z^T.card ≤ ∏ p ∈ T, (p:ℝ) := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by linarith) (fun p h =>
      (inWindow (hp (mem_filter.mp h).1)).2.1)
  rw [← Nat.cast_prod] at hh
  exact hh.trans (le_trans (by exact_mod_cast Nat.le_of_dvd hn hd) hu)

theorem budget_mark (hp : P ⊆ window Z) (hz : 1 < Z)
    (he : ∀ n ∈ E, 0 < n ∧ (n:ℝ) ≤ Z^K) : (marked P E).card ≤ E.card*K := by
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s:=E) (fun n h => budget_prime hp hz (he n h).1 (he n h).2)

theorem average (hp : P.Nonempty) (M : ℕ → Finset ℕ)
    (h : ∀ p ∈ P, (M p).card ≤ K) :
    ∃ ρ ∈ P, (P.filter fun p => ρ ∈ M p).card ≤ K := by
  by_contra! he
  have hh := sum_lt_sum_of_nonempty hp he
  have eq : (∑ ρ ∈ P, (P.filter fun p => ρ ∈ M p).card) =
      ∑ p ∈ P, (P.filter fun ρ => ρ ∈ M p).card := by
    trans ∑ ρ ∈ P, ∑ p ∈ P, if ρ ∈ M p then 1 else 0
    · simp only [sum_boole,Nat.cast_id]
    rw [sum_comm]
    simp only [sum_boole,Nat.cast_id]
  rw [eq] at hh
  refine hh.not_ge (sum_le_sum fun p h' => ?_)
  exact (card_le_card (show (P.filter fun ρ => ρ ∈ M p) ⊆ M p from
    fun _ hx => (mem_filter.mp hx).2)).trans (h p h')

theorem thin_down (P E : Finset ℕ) :
    P.card ≤ (P \ E).card + E.card := by
  conv_lhs => rw [← card_sdiff_add_card_inter P E]
  exact Nat.add_le_add_left (card_le_card inter_subset_right) _

end PowerClasses
