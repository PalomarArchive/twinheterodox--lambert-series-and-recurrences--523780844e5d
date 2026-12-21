module

public import FormPrimes.Power.Prescribe

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset Real Filter
open scoped Classical Topology

theorem residual {f g : ℕ → ℝ} {x y : ℝ}
    (hf : HasSum f x) (hg : HasSum g y) (J : ℕ)
    (h : ∀ i ≥ J, |f i| ≤ g i) :
    |x - ∑ i ∈ range J, f i| ≤ y - ∑ i ∈ range J, g i := by
  apply le_of_tendsto_of_tendsto
    (hf.tendsto_sum_nat.sub (tendsto_const_nhds (x:=∑ i ∈ range J, f i))).abs
    (hg.tendsto_sum_nat.sub (tendsto_const_nhds (x:=∑ i ∈ range J, g i)))
  filter_upwards [eventually_ge_atTop J] with N hN
  simp only [← sum_Ico_eq_sub _ hN]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h i (mem_Ico.mp hi).1)

namespace Sieve
def topBound (H : ℕ) := 96 * exp 2000 * (H:ℝ)^9

variable {a : ℕ → ℤ} {C H n j b : ℕ}

theorem Route.bound (U : Route) (hn : n ∈ U.draw.pool) (he : ¬U.sched.Excess U.a n)
    (hH : 0 < H) (hd : ∀ j, U.d j ≤ H*(j+1)^3) (hj : 1 ≤ j) :
    ((n+j).divisors.card:ℝ) ≤ topBound H * ((j:ℝ)+1)^161 := by
  by_cases hl : j ≤ length U.t
  · let g := (U.a+j).gcd (modulus U.G)
    have hg : g ∣ U.d j := U.trace.divides j Nat.ModEq.rfl
    have hu : (g.divisors.card:ℝ) ≤ (H:ℝ)*((j:ℝ)+1)^3 := by
      exact_mod_cast (Nat.card_divisors_le_self _).trans
        ((Nat.le_of_dvd (U.pos j) hg).trans (hd j))
    have hh := U.sched.load hn he (i:=0) (by simp [Route.sched]) (j:=j)
      (mem_Icc.mpr ⟨hj,hl⟩)
    change ((n+j).divisors.card:ℝ) ≤ Schedule.cap 1 j g * g.divisors.card at hh
    refine hh.trans ?_
    rw [Schedule.cap,Nat.cast_one,one_pow,mul_one,mul_assoc,← pow_succ]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) (by positivity)).trans ?_
    rw [mul_pow,← pow_mul,topBound,show 161 = 134 + 3*9 by rfl,pow_add _ 134 (3*9)]
    rw [mul_mul_mul_comm (96 * exp 2000) _ ((H:ℝ)^9)]
  have h1 : n < length U.t := (U.draw.mem.mp hn).1
  refine le_trans (show ((n+j).divisors.card:ℝ) ≤ 2*((j:ℝ)+1) by
    exact_mod_cast (Nat.card_divisors_le_self _).trans (by omega : n+j ≤ 2*(j+1))) ?_
  have h2 : (1:ℝ) ≤ (H:ℝ)^9 := one_le_pow₀ (by exact_mod_cast hH)
  refine mul_le_mul ?_ (le_self_pow₀ (by simp) (by decide)) (by positivity) (by unfold topBound; positivity)
  unfold topBound
  have h3 : (1:ℝ) ≤ exp 2000 := one_le_exp_iff.mpr (by norm_num)
  nlinarith

def fee (C H : ℕ) := (C:ℝ) * topBound H * 2^161
def bill (C H i : ℕ) := fee C H * (((i:ℝ)+1)^161*(1/2:ℝ)^i)

theorem pay (ha : ∀ d, |a d| ≤ C) (hb : 2 ≤ b) (i : ℕ)
    (h : ((n+(i+1)).divisors.card:ℝ) ≤ topBound H * (((i+1:ℕ):ℝ)+1)^161) :
    |(contribution a (n+(i+1)):ℝ)/(b:ℝ)^(i+1)| ≤ bill C H i := by
  have hn : 0 ≤ topBound H := by unfold topBound; positivity
  have h1 : (2:ℝ)^i ≤ (b:ℝ)^(i+1) :=
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) _).trans
      (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega)) (by omega))
  rw [abs_div,abs_of_pos (by positivity : 0 < (b:ℝ)^(i+1))]
  refine (div_le_div₀ (by positivity) ((digit_size ha _).trans (mul_le_mul_of_nonneg_left h (by positivity)))
    (by positivity) h1).trans ?_
  rw [bill,fee,one_div,inv_pow,← mul_assoc _ _ ((2:ℝ)^i)⁻¹,← div_eq_mul_inv,
    mul_assoc _ (2^161),← mul_pow,mul_assoc (C:ℝ) (topBound H)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) i]) _) hn) (by positivity)) (by positivity)

theorem pays (C H : ℕ) : HasSum (bill C H) (fee C H * price 161) :=
  (price_sum 161).mul_left _

theorem buffer (C H : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J in atTop, fee C H * price 161 - ∑ i ∈ range J, bill C H i < ε := by
  have h := (pays C H).tendsto_sum_nat
  have ht := (tendsto_const_nhds (x:=fee C H * price 161)).sub h
  rw [sub_self] at ht
  exact ht.eventually (gt_mem_nhds he)

end Sieve
end PowerClasses
