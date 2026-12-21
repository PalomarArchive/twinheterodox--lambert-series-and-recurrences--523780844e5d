module

public import FormPrimes.Power.Lists
public import Mathlib.Data.Nat.ChineseRemainder

@[expose] public section
noncomputable section
namespace PowerClasses.Sieve
open Finset Real Filter
open scoped Classical Topology

def wheel (D : ℕ) := D.lcmUpto^32

variable {D p W d n : ℕ}

theorem wheel_pos (D : ℕ) : 0 < wheel D :=
  pow_pos (Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero D)) _

theorem wheel_le {t : ℝ} (hd : (D:ℝ) ≤ t/100000) :
    (wheel D:ℝ) ≤ exp (t/100) := by
  rw [← log_le_iff_le_exp (by exact_mod_cast wheel_pos D),wheel,Nat.cast_pow,log_pow]
  norm_num
  linarith [log_lcm D]

theorem wheel_small (hp : p.Prime) (h : p ∣ wheel D) : p ≤ D := by
  have hv := hp.mem_primeFactors (hp.dvd_of_dvd_pow h) (Nat.lcmUpto_ne_zero D)
  rw [Nat.primeFactors_lcmUpto] at hv
  exact Nat.le_of_mem_primesLE hv

theorem wheel_large (hp : p.Prime) (h : D < p) : (wheel D).Coprime p :=
  (hp.coprime_iff_not_dvd.mpr fun he => h.not_ge (wheel_small hp he)).symm

theorem large_part (hp : p.Prime) (h : p ≤ D) :
    D^16 ≤ part p (wheel D) := by
  have hl : 1 ≤ Nat.log p D := (Nat.le_log_iff_pow_le hp.one_lt
    (hp.pos.trans_le h).ne').mpr (by simpa using h)
  have hd := (Nat.lt_pow_succ_log_self hp.one_lt D).le
  rw [part,wheel,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_lcmUpto _ hp]
  refine (Nat.pow_le_pow_left hd _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hp.pos (by omega)

theorem wheel_dvd (hd : 0 < d) (h : d ≤ D^16)
    (hs : ∀ p : ℕ, p.Prime → p ∣ d → p ≤ D) : d ∣ wheel D := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases he : k = 0
  · simp [he]
  have h' := hs p hp (dvd_trans (dvd_pow_self _ he) hk)
  have hle : p^k ≤ p^(wheel D).factorization p :=
    ((Nat.le_of_dvd hd hk).trans h).trans (large_part hp h')
  exact (hp.pow_dvd_iff_le_factorization (wheel_pos _).ne').mpr
    ((pow_le_pow_iff_right₀ hp.one_lt).mp hle)

theorem precise (hd : D * Nat.gcd n (wheel D) ≤ D^16)
    (hp : p.Prime) (h : p ≤ D) (hdv : p * Nat.gcd n (wheel D) ∣ n) : False := by
  have hg := Nat.gcd_pos_of_pos_right n (wheel_pos D)
  have hw : p * Nat.gcd n (wheel D) ∣ wheel D := by
    refine wheel_dvd (Nat.mul_pos hp.pos hg) ((Nat.mul_le_mul_right _ h).trans hd) ?_
    intro q hq hq'
    rcases hq.dvd_mul.mp hq' with h₁|h₁
    · rwa [((Nat.prime_dvd_prime_iff_eq hq hp).mp h₁)]
    exact wheel_small hq (dvd_trans h₁ (Nat.gcd_dvd_right ..))
  have ht := Nat.le_of_dvd hg (Nat.dvd_gcd hdv hw)
  exact (lt_mul_of_one_lt_left hg hp.one_lt).not_ge ht

def Tracks (W site : ℕ) (d : ℕ → ℕ) :=
  ∀ j n : ℕ, n ≡ site [MOD W] → ∀ p k : ℕ, p.Prime → p^k ∣ W →
    (p^k ∣ n+j ↔ p^k ∣ d j)

theorem Tracks.divides {site : ℕ} {a : ℕ → ℕ} (h : Tracks W site a)
    (j : ℕ) (hn : n ≡ site [MOD W]) : Nat.gcd (n+j) W ∣ a j := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  exact (h j n hn p k hp (dvd_trans hk (Nat.gcd_dvd_right ..))).mp
    (dvd_trans hk (Nat.gcd_dvd_left ..))

theorem Tracks.equal {site : ℕ} {a : ℕ → ℕ} (h : Tracks W site a)
    {j : ℕ} (hn : n ≡ site [MOD W]) (hd : a j ∣ W) : Nat.gcd (n+j) W = a j := by
  refine Nat.dvd_antisymm (h.divides j hn) (Nat.dvd_gcd ?_ hd)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  exact fun p k hp hk => (h j n hn p k hp (dvd_trans hk hd)).mpr hk

end PowerClasses.Sieve
