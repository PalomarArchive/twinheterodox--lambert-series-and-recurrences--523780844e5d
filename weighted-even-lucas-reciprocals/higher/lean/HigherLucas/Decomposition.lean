module

public import HigherLucas.Fragment

@[expose] public section
noncomputable section
namespace HigherLucas
open Finset Polynomial

variable {c d : ℝ} {s : Finset ℕ} {v : ℕ → ℝ} {A : ℕ}

lemma poles_degree (A : ℕ) (hn : ∀ i ∈ s, v i ≠ 0) :
    (poles s v A).natDegree = s.card * A := by
  rw [poles,Polynomial.natDegree_prod _ _ (fun i _ ↦ pow_ne_zero _ (linear_ne _))]
  exact (Finset.sum_congr rfl fun i hi ↦ by rw [natDegree_pow,linear_degree (hn i hi),mul_one]).trans
    (by simp)

lemma fragment_degree (hA : 0 < A) {i : ℕ} (hi : i ∈ s)
    (hn : ∀ i ∈ s, v i ≠ 0) (P : ℝ[X]) :
    (fragment s v A P i).natDegree < s.card * A := by
  rw [fragment]
  apply lt_of_le_of_lt (natDegree_mul_le)
  rw [poles_degree A (fun _ hj ↦ hn _ (mem_of_mem_erase hj))]
  have he : s.card * A = A + (s.erase i).card * A := by
    have h := congrArg (fun k ↦ k*A) (card_erase_add_one hi)
    simpa [add_mul,add_comm] using h.symm
  rw [he]
  apply Nat.add_lt_add_right
  apply lt_of_le_of_lt natDegree_comp_le
  rw [linear_degree (hn i hi),mul_one]
  exact crop_degree _ hA

theorem decomposition (hA : 0 < A) (hn : ∀ i ∈ s, v i ≠ 0) (hv : Set.InjOn v s)
    (P : ℝ[X]) (hp : P.natDegree < s.card*A) :
    P = ∑ i ∈ s, fragment s v A P i := by
  have hd : poles s v A ∣ P - ∑ i ∈ s, fragment s v A P i := by
    apply Finset.prod_dvd_of_coprime
    · exact fun i hi j hj hij ↦ (linear_coprime (fun e ↦ hij (hv hi hj e))).pow
    intro i hi
    rw [← add_sum_erase _ _ hi, ←sub_sub]
    refine dvd_sub (fragment_clear A hi (hn i hi) hv P) (Finset.dvd_sum ?_)
    intro j hj
    have hi' : i ∈ s.erase j := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi') _
  by_contra h
  have hh := natDegree_le_of_dvd hd (sub_ne_zero.mpr h)
  rw [poles_degree A hn] at hh
  have ht : (∑ i ∈ s, fragment s v A P i).natDegree ≤ s.card*A-1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    have := fragment_degree hA hi hn P
    omega
  have hh' := hh.trans (natDegree_sub_le _ _)
  omega

end HigherLucas
