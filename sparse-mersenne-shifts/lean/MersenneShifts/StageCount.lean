module
public import MersenneShifts.Counts
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts.Stages

open Real

/-- A uniform lower bound on the gain in log position in a single stage. -/
def grows (m n : ℕ) :=
  log (m:ℝ) + 1 + log (log m) / 4 ≤ log n

theorem charge (t : ℝ) (ht : 1 ≤ t) :
    (t+1)*log (t+1) ≤ t*log t + log t + 2 := by
  have hp : 0 < t := by linarith
  have hi := log_le_sub_one_of_pos (show 0 < (t+1)/t by positivity)
  rw [log_div (by positivity) hp.ne'] at hi
  have hh : log (t+1) - log t ≤ 1/t := by linarith [show (t+1)/t = 1+1/t by field_simp]
  have h1 := (le_div_iff₀ hp).mp hh
  have h2 := hh.trans (one_div_le_one_div_of_le zero_lt_one ht)
  linarith

theorem total {m : ℕ → ℕ} (h0 : 1 ≤ log (m 0)) (h : ∀ i, grows (m i) (m (i+1))) (k : ℕ) :
    (k:ℝ)+1 ≤ log (m k) ∧ ((k:ℝ)+1)*log ((k:ℝ)+1) ≤ 4*log (m k) := by
  induction k with
  | zero => norm_num; constructor <;> linarith
  | succ k ih =>
    have hg := h k
    unfold grows at hg
    have hk : 1 ≤ (k:ℝ)+1 := by simp
    have hl := log_le_log (by positivity) ih.1
    push_cast
    constructor <;> linarith [log_nonneg hk,charge _ hk]

theorem stretch {t d : ℝ} (ht : 1 ≤ t) (hd : 0 < d)
    (h : t * log t ≤ 4*d) : t * log d ≤ 9*d := by
  have hp : 0 < t := by linarith
  have hi := log_le_sub_one_of_pos (show 0 < d/t^2 by positivity)
  rw [log_div hd.ne' (by positivity),log_pow] at hi
  norm_num at hi
  have e : d/t^2 ≤ d/t := by
    exact div_le_div_of_nonneg_left hd.le hp (by nlinarith)
  have hc : log d - 2*log t ≤ d/t := by linarith
  linarith [(le_div_iff₀ hp).mp hc]

/-- The unfinished final stage may be charged its full cost. -/
theorem budget {m : ℕ → ℕ} (h0 : 1 ≤ log (m 0)) (h : ∀ i, grows (m i) (m (i+1)))
    {X k B : ℕ} (hx : m k ≤ X) {u : ℕ → ℝ} (hc : count u X ≤ B*(k+1))
    (hl : 1 < log X) : (count u X:ℝ) ≤ 9 * B * (log X / log (log X)) := by
  obtain ⟨hk,he⟩ := total h0 h k
  have hm : 0 < (m k:ℝ) := by
    by_contra! hn
    rw [le_antisymm hn (by positivity),log_zero] at hk
    linarith
  have hle := log_le_log hm (show (m k:ℝ) ≤ X by exact_mod_cast hx)
  have hb := stretch (t:=(k:ℝ)+1) (by simp) (lt_trans zero_lt_one hl) (by linarith)
  have hu : (count u X:ℝ) ≤ B*((k:ℝ)+1) := by exact_mod_cast hc
  refine hu.trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (log_pos hl)]
  linarith [mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ B by positivity)]

end MersenneShifts.Stages
