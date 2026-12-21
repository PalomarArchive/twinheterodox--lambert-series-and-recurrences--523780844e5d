module

public import RareRepeats.Locate

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

namespace Trial
open Mesh Real Filter

def D (H : ℕ) := 160000000 * (H+1)^2

structure Wide (H r : ℕ) : Prop where
  hr : 4 ≤ r
  hF : (F H)^2 ≤ 2^r
  hH : 2*H ≤ 2^r
  grow : 200000*r^2 ≤ 2^r
  primes : Plenty r

variable {N H r : ℕ}

theorem wide (h : PrimeEstimate) (H : ℕ) : ∀ᶠ r in atTop, Wide H r := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  filter_upwards [eventually_ge_atTop 4,ht.eventually (eventually_ge_atTop ((F H)^2)),
    ht.eventually (eventually_ge_atTop (2*H)),growth 200000 2,plenty h] with r a b c d e
  exact ⟨a,b,c,by exact_mod_cast d.le,e⟩

structure District (H r N : ℕ) : Prop extends Wide H r where
  large : 2^(D H*r) ≤ N

def time (N : ℕ) := log N / 80000

theorem District.size (h : District H r N) : 2^r ≤ N := by
  have : 0 < D H := by unfold D; positivity
  exact (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left r this)).trans h.large

theorem District.pos (h : District H r N) : 0 < N := by
  exact lt_of_lt_of_le (by positivity) h.size

theorem District.distance (h : District H r N) :
    1000 * ((H:ℝ)+1)^2 * r ≤ time N := by
  have hl := log_le_log (by positivity : (0:ℝ) < 2^(D H*r)) (by exact_mod_cast h.large : (2:ℝ)^(D H*r) ≤ N)
  rw [log_pow] at hl
  have ht := mul_le_mul_of_nonneg_left Screen.Sieve.log_two_lower
    (show (0:ℝ) ≤ ↑(D H*r) by positivity)
  unfold D at hl ht
  push_cast at hl ht
  unfold time
  linarith only [hl,ht]

theorem District.long (h : District H r N) : 1000*(r:ℝ) ≤ time N := by
  refine le_trans ?_ h.distance
  have hl : (1:ℝ) ≤ ((H:ℝ)+1)^2 := one_le_pow₀ (by simp)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem District.clock (h : District H r N) : 1 ≤ time N := by
  have : (4:ℝ) ≤ r := by exact_mod_cast h.hr
  linarith [h.long]

theorem District.rate (h : District H r N) (M : ℕ) (hm : 0 < M) (hu : M ≤ 8*2^r) :
    log M ≤ 2*(r:ℝ) := by
  have ht : (M:ℝ) ≤ 2^(r+3) := by
    rw [pow_add,mul_comm]
    norm_num
    exact_mod_cast hu
  have hs := log_le_log (by exact_mod_cast hm : (0:ℝ) < M) ht
  rw [log_pow] at hs
  push_cast at hs
  have : (4:ℝ) ≤ r := by exact_mod_cast h.hr
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end Trial
end RareRepeats
