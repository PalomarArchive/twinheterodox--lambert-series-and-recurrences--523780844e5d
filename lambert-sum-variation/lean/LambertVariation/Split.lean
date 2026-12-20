module

public import LambertVariation.Channel

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve
open scoped Classical BigOperators

variable {I J : Type} [Fintype I] {S : Finset ℕ} {s t : Finset J}
  {u : J → ℕ → Test I} {p : ℕ} {L : List ℕ}

def gate (t : Finset J) (k : J → ℕ) := ∏ i ∈ t, (if k i = 0 then (0:ℝ) else -1)
def next (t : Finset J) (k : J → ℕ) := fun i => if i ∈ t then k i-1 else k i

def predicted (s : Finset J) (L : List ℕ) (k : J → ℕ) :=
  ∏ i ∈ s, trunc L (k i) density

def tensor {I : Type} (u : J → ℕ → Test I) (s : Finset J) (L : List ℕ) (k : J → ℕ) :=
  ∏ i ∈ s, (fun x => trunc L (k i) (fun q => u i q x) : Test I)

def observed (u : J → ℕ → Test I) (s : Finset J) (L : List ℕ) (k : J → ℕ) :=
  mean (modulus L.toFinset) (tensor u s L k)

theorem gate_le (t : Finset J) (k : J → ℕ) : |gate t k| ≤ 1 := by
  rw [gate,abs_prod]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  split <;> norm_num

theorem split (s : Finset J) (p : ℕ) (L : List ℕ) (k : J → ℕ) (f : J → ℕ → ℝ) :
    (∏ i ∈ s, trunc (p::L) (k i) (f i)) =
      ∑ t ∈ s.powerset, gate t k * ((∏ i ∈ t, f i p) *
        ∏ i ∈ s, trunc L (next t k i) (f i)) := by
  have he (i) : trunc (p::L) (k i) (f i) =
      ((if k i = 0 then (0:ℝ) else -1)*f i p*trunc L (k i-1) (f i))+trunc L (k i) (f i) := by
    cases k i with
    | zero => simp [trunc_zero]
    | succ n => simp only [trunc,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel];ring
  simp_rw [he]
  rw [prod_add]
  refine sum_congr rfl fun t ht => ?_
  have he' : (∏ i ∈ s, trunc L (next t k i) (f i)) =
      (∏ i ∈ t, trunc L (k i-1) (f i))*(∏ i ∈ s\t, trunc L (k i) (f i)) := by
    rw [← prod_sdiff (mem_powerset.mp ht) (f:=fun i => trunc L (next t k i) (f i)),mul_comm]
    congr 1
    · exact prod_congr rfl fun i hi => by rw [next,ite_eq_left hi]
    · exact prod_congr rfl fun i hi => by rw [next,ite_eq_right (mem_sdiff.mp hi).2]
  rw [he',gate,prod_mul_distrib,prod_mul_distrib]
  ring

theorem predicted_step (s : Finset J) (p : ℕ) (L : List ℕ) (k : J → ℕ) :
    predicted s (p::L) k = ∑ t ∈ s.powerset,
      gate t k * (density p^t.card * predicted s L (next t k)) := by
  simpa only [predicted,prod_const] using split s p L k (fun _ => density)

theorem observed_step (hl : (p::L).Nodup) (h : Channel u s (p::L).toFinset) (k : J → ℕ) :
    observed u s (p::L) k = ∑ t ∈ s.powerset, gate t k *
      (mean p (∏ i ∈ t, u i p) * observed u s L (next t k)) := by
  rw [List.nodup_cons] at hl
  rw [List.toFinset_cons] at h
  have hp := (h.fit.primes p (mem_insert_self ..))
  have hp' : p ∉ L.toFinset := by simpa using hl.1
  have hd := (h.sub (subset_insert p _))
  have hz := modulus_pos hd.fit
  have hc : p.Coprime (modulus L.toFinset) :=
    Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp (hd.fit.primes q hq)).mpr (by rintro rfl; contradiction)
  have he : modulus (p::L).toFinset = p*modulus L.toFinset := by
    rw [List.toFinset_cons,modulus,modulus,prod_insert hp']
  conv_lhs =>
    rw [observed,he,mean]
    enter [2,x]
    rw [tensor,eval_prod,split s p L k (fun i q => u i q (point x))]
  rw [expect_sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have hr : repeats (modulus L.toFinset) (tensor u s L (next t k)) := by
    intro x y hxy
    rw [tensor,eval_prod,eval_prod]
    exact prod_congr rfl fun i hi => (pay hl.2 (next t k i) (u i)
      (fun _ hq => hd.pay hi hq)).period x y hxy
  rw [← mul_expect,observed,← independent hp.pos hz hc
    (h.product (mem_powerset.mp ht) (mem_insert_self ..)).2 hr (dvd_refl _) (Nat.mul_pos hp.pos hz)]
  simp only [mean,Pi.mul_apply,tensor,eval_prod]

end LambertVariation.Mesh
