module

public import RareRepeats.Fractions

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

open RareRepeats.Path

def Spaced (b : ℕ → Bool) :=
  ∀ i j, b i = true → b j = true → i < j → 100*i ≤ 97*j

def Weight (f : ℕ → ℝ) :=
  ∀ i, 0 < i → 0 < f i ∧ f i ≤ 2*q i ∧ ∃ n : ℕ, 0 < n ∧ n ≤ 2^i ∧ Clears n (f i)

theorem weight_w : Weight w := by
  intro i hi
  have h : 1 < 2^i := one_lt_pow₀ (by decide) hi.ne'
  exact ⟨wp hi,wq hi,_,by omega,Nat.sub_le _ 1,Clears.mersenne hi⟩

theorem weight_q : Weight q := by
  intro i _
  exact ⟨qp i,by linarith [qp i],_,by positivity,le_rfl,Clears.dyadic i⟩

variable {f : ℕ → ℝ} {b : ℕ → Bool}

theorem small_den (hf : Weight f) (hb : Spaced b) (i : ℕ) :
    ∃ j ≤ i, (j = 0 ∨ b j = true) ∧ ∃ n : ℕ, 0 < n ∧ n ≤ 2^(100*j) ∧
      Clears n (tab f b i) := by
  induction i with
  | zero => exact ⟨0,le_rfl,.inl rfl,1,by decide,by simp,by simpa [tab,cost] using Clears.zero⟩
  | succ i ih =>
    obtain ⟨j,hj,hb',n,hn,hn',hc⟩ := ih
    have eq : tab f b (i+1) = tab f b i + Path.take f b (i+1) := by
      unfold tab
      rw [cost_join _ (Nat.zero_le i) (Nat.le_succ _),cost_one]
    rw [eq]
    by_cases h : b (i+1) = true
    · obtain ⟨m,hm,hm',hd⟩ := (hf (i+1) (by omega)).2.2
      have hv : 100*j + (i+1) ≤ 100*(i+1) := by
        rcases hb' with rfl|hu
        · omega
        · have := hb _ _ hu h (by omega);omega
      refine ⟨_,le_rfl,.inr h,_,Nat.mul_pos hn hm,?_,by simpa [Path.take,h] using hc.add hd⟩
      refine (Nat.mul_le_mul hn' hm').trans ?_
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) hv
    exact ⟨_,by omega,hb',_,hn,hn',by simpa [Path.take,h] using hc⟩

end RareRepeats
