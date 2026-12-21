module

public import FormPrimes.Power.Uniform
public import FormPrimes.Power.Sites

@[expose] public section
noncomputable section
namespace PowerClasses.Sieve
open Finset Real
open scoped Classical

def length (t : ℝ) : ℕ := ⌈exp (65536*t)⌉₊

theorem length_lb (t : ℝ) : exp (65536*t) ≤ length t := Nat.le_ceil _

theorem length_ub {t : ℝ} (ht : 1 ≤ t) :
    4*(length t:ℝ) ≤ exp (100000*t) := by
  have e := one_le_exp_iff.mpr (by linarith : 0 ≤ 65536*t)
  have h : (length t:ℝ) ≤ 2*exp (65536*t) := by
    unfold length
    linarith [Nat.ceil_lt_add_one (exp_pos (65536*t)).le]
  have h8 : 8 ≤ exp (34464*t) := by linarith [add_one_le_exp (34464*t)]
  rw [show 100000*t=34464*t+65536*t by ring,exp_add]
  nlinarith


theorem prime_penalty {p : ℕ} (hp : Nat.Prime p) : penalty p = 2 := by
  have he : p.primeFactors = {p} := by
    ext q
    rw [mem_singleton]
    exact ⟨fun h => (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors h) hp).mp
      (Nat.dvd_of_mem_primeFactors h),fun h => h.symm ▸ hp.mem_primeFactors_self⟩
  simp [penalty,he]

theorem Sample.escaped (D : Sample) {s g p : ℕ} {x : ℝ}
    (hg : (D.a+s).gcd D.W = g) (hx : x ≤ D.t)
    (h : ∀ n ∈ D.pool, p ∈ ((n+s)/g).primeFactors → x < log p) :
    D.Loss (fun n => p ∈ ((n+s)/g).primeFactors) (5*exp (-x)) := by
  by_cases he : ∃ n ∈ D.pool, p ∈ ((n+s)/g).primeFactors
  · obtain ⟨n,hn,hp⟩ := he
    have h1 := Nat.prime_of_mem_primeFactors hp
    have h2 := exp_lt_exp.mpr (h n hn hp)
    rw [exp_log (by exact_mod_cast h1.pos)] at h2
    have h3 : D.Loss (fun n => p ∣ (n+s)/g) (2*penalty p/p + exp (-59000*D.t)) :=
      D.incidence hg h1.pos
    refine (h3.mono (fun _ _ => Nat.dvd_of_mem_primeFactors)).weaken ?_
    rw [prime_penalty h1]
    have ht := D.ht
    have h4 := exp_le_exp.mpr (by linarith : -59000*D.t ≤ -x)
    have h5 : 2*2/(p:ℝ) ≤ 4*exp (-x) := by
      rw [exp_neg,← div_eq_mul_inv]
      norm_num
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2.le
    linarith
  · have hh : ∑ n ∈ D.pool, mark (p ∈ ((n+s)/g).primeFactors) = 0 :=
      sum_eq_zero fun n hn => mark_no (fun h' => he ⟨n,hn,h'⟩)
    exact hh.le.trans (mul_nonneg D.base_nn (by positivity))


end PowerClasses.Sieve
