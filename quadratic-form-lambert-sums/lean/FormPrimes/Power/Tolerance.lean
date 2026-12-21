module

public import FormPrimes.Power.Screening

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular
open Real Filter

def room (i : ℕ) := exp (√i)
def powerBudget (D : ℕ) := 8+295*(8*D+1)
def limitCount (D i : ℕ) := room i ^ powerBudget D

variable {i j L D r : ℕ} {B C g : ℝ}

theorem room_mono : Monotone room :=
  fun _ _ h => exp_le_exp.mpr (sqrt_le_sqrt (Nat.cast_le.mpr h))

theorem room_one (i : ℕ) : 1 ≤ room i := one_le_exp_iff.mpr (sqrt_nonneg _)

theorem room_big : Tendsto room atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem room_index (i : ℕ) : (i:ℝ)+1 ≤ room i^2 := by
  have he := add_one_le_exp (√i)
  change _ ≤ exp (√i)^2
  nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) i),sqrt_nonneg (i:ℝ)]

theorem room_power (k : ℕ) :
    ∀ᶠ i : ℕ in atTop, room i ^ k ≤ (5/4:ℝ)^i := by
  have h := log_pos (show (1:ℝ) < 5/4 by norm_num)
  filter_upwards [(tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (↑k/log (5/4)))] with i hi
  have he := (div_le_iff₀ h).mp (show (k:ℝ)/log (5/4) ≤ √i from hi)
  rw [room,← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,log_exp]
  calc
    _ ≤ √i*log (5/4)*√i := mul_le_mul_of_nonneg_right he (sqrt_nonneg _)
    _ = _ := by rw [mul_right_comm,← sq,sq_sqrt (by positivity)]

theorem charge (D : ℕ) (hi : exp 18 ≤ room i) (hL : (L:ℝ) ≤ room i)
    (hb : 0 ≤ B) (hb' : B ≤ room i) (hc : 0 ≤ C) (hc' : C ≤ room i) :
    4*C*factorCost D ((L*i)^2)*B * (4*L*i*(i+1:ℝ)) ≤ limitCount D i := by
  have hx := room_one i
  have h16 : 16 ≤ room i := (show (16:ℝ) ≤ exp 18 by linarith [add_one_le_exp 18]).trans hi
  have hv := room_index i
  have hi' : (i:ℝ) ≤ room i^2 := by linarith
  have h1 : (↑((L*i)^2:ℕ):ℝ) ≤ room i ^ 6 := by
    push_cast
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul hL hi' (by positivity) (by linarith)) 2).trans_eq ?_
    ring
  have h2 : factorCost D ((L*i)^2) ≤ (room i^295)^(8*D+1) := by
    unfold factorCost
    apply pow_le_pow_left₀ (by positivity)
    refine (mul_le_mul hi (pow_le_pow_left₀ (by positivity) h1 49) (by positivity)
      (by linarith)).trans_eq ?_
    ring
  rw [show 4*C*factorCost D ((L*i)^2)*B*(4*L*i*(i+1:ℝ)) =
    16*C*B*L*i*(i+1:ℝ)*factorCost D ((L*i)^2) by ring]
  have h3 : 16*C*B*L*i*(i+1:ℝ) ≤ room i*room i*room i*room i*room i^2*room i^2 := by
    have hp : 0 < room i := by linarith
    gcongr
  refine (mul_le_mul h3 h2 (by unfold factorCost;positivity)
    (by have : 0 < room i := by linarith
        positivity)).trans_eq ?_
  rw [limitCount,powerBudget,pow_add,pow_mul]
  ring

def Tolerates (D r J : ℕ) : Prop :=
  ∀ i : ℕ, J < i → room i ^ (1+(powerBudget D+1)*r) ≤ (5/4:ℝ)^i

theorem tolerates (D r : ℕ) : ∀ᶠ J : ℕ in atTop, Tolerates D r J := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp (room_power (1+(powerBudget D+1)*r))
  exact eventually_atTop.mpr ⟨j,fun _ h i hi => hj i (h.trans hi.le)⟩

theorem tally_limit {J W n : ℕ} (Y : RowPoly D) (ht : Tolerates D r J)
    (hi : J < i) (hw : 2 ≤ W) (hn : Y.value n ≠ 0) (hu : (Y.value n).natAbs ≤ W^r)
    (hg : (Y.content.divisors.card:ℝ) ≤ room i) (he : 3 ≤ room i)
    (hy : (Y.tally W n:ℝ) ≤ limitCount D i) :
    ((Y.value n).natAbs.divisors.card:ℝ) ≤ (5/4:ℝ)^i := by
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (Y.count hw hn hu)
  push_cast at hc
  refine hc.trans (le_trans ?_ (ht _ hi))
  rw [pow_add,pow_one,pow_mul,pow_succ]
  have h1 := one_le_pow₀ (room_one i) (n:=powerBudget D)
  refine mul_le_mul hg (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) (by linarith)
  unfold limitCount at hy
  nlinarith

end Modular

end PowerClasses
