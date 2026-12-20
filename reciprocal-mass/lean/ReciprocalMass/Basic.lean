module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace ReciprocalMass

/-- Coefficient at n after grouping the dilates with indices in S. -/
def grouped (A : ℕ → Prop) [DecidablePred A] (S : Finset ℕ) (c : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ S, if j ∣ n ∧ A (n/j) then c j else 0

def NewPrimes (A : ℕ → Prop) : Prop :=
  ∀ B : ℕ, ∃ d p : ℕ, A d ∧ p.Prime ∧ B < p ∧ p ∣ d

/-- The logarithmic blocks with *all* primes and their doubles allowed. -/
def Blocks (d : ℕ) : Prop :=
  (∃ k : ℕ, 3 ≤ k ∧ k ∣ d ∧ (k:ℝ) ≤ Real.log d ∧ Real.log d < (k:ℝ)+1) ∨
    d.Prime ∨ ∃ p : ℕ, p.Prime ∧ d = 2*p

-- Proofs

private theorem isolate {A : ℕ → Prop} [DecidablePred A] {S : Finset ℕ} {c : ℕ → ℚ}
    {j d : ℕ} (hj : j ∈ S) (hp : 0 < j) (hd : A d)
    (h : ∀ i ∈ S, i ≠ j → i ∣ j*d → A (j*d/i) → False) :
    grouped A S c (j*d) = c j := by
  unfold grouped
  rw [Finset.sum_eq_single j]
  · simp [Nat.mul_div_cancel_left _ hp,hd]
  · intro i hi hne
    exact ite_eq_right fun hw => h i hi hne hw.1 hw.2
  · exact fun hn => (hn hj).elim

private theorem smaller {j i d : ℕ} (h : j < i) (hd : 0 < d) : j*d/i < d :=
  (Nat.div_lt_iff_lt_mul (by omega : 0 < i)).mpr (by
    rw [Nat.mul_comm d]; exact Nat.mul_lt_mul_of_pos_right h hd)

-- Target
/-- A prime beyond every multiplier isolates a coefficient arbitrarily far out. -/
theorem fresh (A : ℕ → Prop) [DecidablePred A] (h0 : ¬ A 0) (hA : NewPrimes A)
    (S : Finset ℕ) (hs : S.Nonempty) (c : ℕ → ℚ)
    (hc : ∀ j ∈ S, 0 < j ∧ c j ≠ 0) (N : ℕ) :
    ∃ n > N, grouped A S c n ≠ 0 := by
  classical
  obtain ⟨d,p,hd,hp,hlarge,hpd⟩ := hA (max N (S.max' hs))
  have h : ∃ e, A e ∧ p ∣ e := ⟨d,hd,hpd⟩
  let x := Nat.find h
  have hx : A x ∧ p ∣ x := Nat.find_spec h
  have hx0 : 0 < x := Nat.pos_of_ne_zero (fun he => h0 (he ▸ hx.1))
  let j := S.min' hs
  have hj : j ∈ S := S.min'_mem hs
  obtain ⟨hj0,hc0⟩ := hc j hj
  refine ⟨j*x,lt_of_lt_of_le (lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hlarge)
    (Nat.le_of_dvd hx0 hx.2)) (Nat.le_mul_of_pos_left x hj0), ?_⟩
  rw [isolate hj hj0 hx.1]
  · exact hc0
  intro i hi hne hdiv hai
  have hlt := smaller (lt_of_le_of_ne (S.min'_le i hi) (Ne.symm hne)) hx0
  have hm : p ∣ i * (j*x/i) := by rw [Nat.mul_div_cancel' hdiv]; exact dvd_mul_of_dvd_right hx.2 _
  have hpi : ¬p ∣ i := fun hh => (not_le_of_gt hlarge)
    ((Nat.le_of_dvd (hc i hi).1 hh).trans ((S.le_max' i hi).trans (le_max_right _ _)))
  exact Nat.find_min h hlt ⟨hai,(hp.dvd_mul.mp hm).resolve_left hpi⟩

private theorem gap (B L : ℕ) : ∃ K : ℕ, 2*B < K ∧
    ∀ k : ℕ, K < k → k ≤ K+L → ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ k := by
  let t := 2*B+1
  let K := L.factorial * t * B.factorial
  refine ⟨K,?_,?_⟩
  · exact lt_of_lt_of_le (show 2*B < t by omega)
      ((Nat.le_mul_of_pos_left t (Nat.factorial_pos L)).trans
        (Nat.le_mul_of_pos_right _ (Nat.factorial_pos B)))
  intro k h₁ h₂
  let i := k-K
  have hi : 0 < i := by omega
  obtain ⟨m,hm⟩ := Nat.dvd_factorial hi (show i ≤ L by omega)
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at hm
    exact (Nat.factorial_pos L).ne' hm
  let v := m*t*B.factorial
  have hv : 0 < v := Nat.mul_pos (Nat.mul_pos hm0 (by unfold t; omega)) (Nat.factorial_pos _)
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show v+1 ≠ 1 by omega)
  refine ⟨p,hp,?_,?_⟩
  · by_contra! small
    have dv : p ∣ v := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos small) _
    exact hp.not_dvd_one (by simpa using Nat.dvd_sub hpd dv)
  · have he : k = i*(v+1) := by
      calc
        k = K+i := by omega
        _ = i*(v+1) := by unfold K v; rw [hm]; ring
    rw [he]; exact dvd_mul_of_dvd_right hpd _

-- Target
/-- No infinite subset of the blocks, even enlarged by primes and their doubles,
admits eventual cancellation after a nontrivial finite rational dilation. -/
theorem blocks (A : ℕ → Prop) [DecidablePred A] (h0 : ¬ A 0)
    (hun : ∀ M : ℕ, ∃ d > M, A d) (ha : ∀ d, A d → Blocks d)
    (S : Finset ℕ) (hs : S.Nonempty) (c : ℕ → ℚ)
    (hc : ∀ j ∈ S, 0 < j ∧ c j ≠ 0) (N : ℕ) :
    ∃ n > N, grouped A S c n ≠ 0 := by
  classical
  by_cases h : NewPrimes A
  · exact fresh A h0 h S hs c hc N
  unfold NewPrimes at h
  push Not at h
  obtain ⟨B,hB⟩ := h
  let L := S.max' hs
  obtain ⟨K,hK,hgap⟩ := gap (max B N) L
  have hK' : 2*B < K ∧ N < K := by omega
  have existsX : ∃ x : ℕ, A x ∧ (K:ℝ)+1 ≤ Real.log x := by
    obtain ⟨M,hM⟩ := exists_nat_gt (Real.exp ((K:ℝ)+1))
    obtain ⟨d,hd,had⟩ := hun M
    exact ⟨d,had,(Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < d))).mpr
      (hM.le.trans (by exact_mod_cast hd.le))⟩
  let x := Nat.find existsX
  have hx : A x ∧ (K:ℝ)+1 ≤ Real.log x := Nat.find_spec existsX
  have hx0 : 0 < x := Nat.pos_of_ne_zero fun e => h0 (e ▸ hx.1)
  have hx' := Real.log_le_sub_one_of_pos (show (0:ℝ) < x by exact_mod_cast hx0)
  have hxK : K < x := by exact_mod_cast (show (K:ℝ) < x by linarith [hx.2])
  have far : (K:ℝ)+L+1 ≤ Real.log x := by
    rcases ha x hx.1 with ⟨k,_,hk,hkl,hku⟩|hp|⟨p,hp,e⟩
    · have hlow : K < k := by exact_mod_cast (show (K:ℝ) < k by linarith [hx.2])
      by_cases small : k ≤ K+L
      · obtain ⟨p,hp,hp',hd⟩ := hgap k hlow small
        exact (hB x p hx.1 hp (by omega) (hd.trans hk)).elim
      exact le_trans (by exact_mod_cast (by omega : K+L+1 ≤ k)) hkl
    · exact (hB x x hx.1 hp (by omega) (dvd_refl _)).elim
    · exact (hB x p hx.1 hp (by omega) (by rw [e]; exact dvd_mul_left _ _)).elim
  let j := S.min' hs
  have hj : j ∈ S := S.min'_mem hs
  obtain ⟨hj0,hc0⟩ := hc j hj
  refine ⟨j*x,lt_of_lt_of_le (by omega : N < x) (Nat.le_mul_of_pos_left _ hj0), ?_⟩
  rw [isolate hj hj0 hx.1]
  · exact hc0
  intro i hi hne hdiv hai
  have hlt := smaller (lt_of_le_of_ne (S.min'_le i hi) (Ne.symm hne)) hx0
  apply Nat.find_min existsX hlt
  refine ⟨hai,?_⟩
  let y := j*x/i
  have hi0 : 0 < (i:ℝ) := by exact_mod_cast (hc i hi).1
  have hy0 : 0 < (y:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (show y ≠ 0 from fun e => h0 (e ▸ (show A y from hai)))
  have hxy : (x:ℝ) ≤ i*(y:ℝ) := by
    exact_mod_cast (show x ≤ i*y by unfold y; rw [Nat.mul_div_cancel' hdiv]; exact Nat.le_mul_of_pos_left x hj0)
  have hh := Real.log_le_log (show (0:ℝ) < x by exact_mod_cast hx0) hxy
  rw [Real.log_mul hi0.ne' hy0.ne'] at hh
  have hiL : (i:ℝ) ≤ L := by exact_mod_cast S.le_max' i hi
  change (K:ℝ) + 1 ≤ Real.log (y:ℝ)
  linarith [Real.log_le_sub_one_of_pos hi0]

end ReciprocalMass
