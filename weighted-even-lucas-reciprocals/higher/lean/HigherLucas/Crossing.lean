module

public import HigherLucas.ApproxError
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace HigherLucas
open Real Filter

/-- The first scale at which the upper envelope crosses a given threshold.
The lower inequality also covers crossing at the first available index m₀. -/
theorem crossing {m₀ n : ℕ} {T A ε : ℝ}
    (hε : 0 < ε) (ha : ε < A) (hm : 2*A ≤ ε*m₀) (hm' : 1 ≤ m₀)
    (hn : m₀ ≤ n) (ht : 0 ≤ T) (ht' : T ≤ (A-ε)*n^2) :
    ∃ m : ℕ, m₀ ≤ m ∧ m ≤ n ∧ T ≤ (A-ε)*m^2 ∧
      (A+ε)*m^2 ≤ T + 3*ε*n^2 + (A+ε)*m₀^2 := by
  have hex : ∃ m : ℕ, m₀ ≤ m ∧ T ≤ (A-ε)*m^2 := ⟨n,hn,ht'⟩
  let m := Nat.find hex
  obtain ⟨hl,hu⟩ : m₀ ≤ m ∧ T ≤ (A-ε)*m^2 := Nat.find_spec hex
  have hmn : m ≤ n := Nat.find_min' hex ⟨hn,ht'⟩
  refine ⟨m,hl,hmn,hu,?_⟩
  have he : (m:ℝ)^2 ≤ (n:ℝ)^2 := by gcongr
  rcases eq_or_lt_of_le hl with hh|hh
  · rw [← hh]
    linarith [show (0:ℝ) ≤ 3*ε*n^2 by positivity]
  have hm1 : 1 ≤ m := by omega
  have hprev : (A-ε)*((m-1:ℕ):ℝ)^2 < T := by
    by_contra! hx
    have h := Nat.find_min' hex (m := m-1) ⟨by omega,hx⟩
    exact (show ¬m ≤ m-1 by omega) h
  rw [Nat.cast_sub hm1,Nat.cast_one] at hprev
  have h0 : 2*A ≤ ε*m := hm.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hε.le)
  have hn' := mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg m)
  have ha' : 0 < A := hε.trans ha
  nlinarith [mul_le_mul_of_nonneg_left he hε.le,
    show 0 ≤ (A+ε)*(m₀:ℝ)^2 by positivity,
    show 0 ≤ ε*(m:ℝ) by positivity]

theorem large_square {C ε : ℝ} (h : 0 < ε) : ∀ᶠ n : ℕ in atTop, C ≤ ε*n^2 := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (C/ε))] with n hn h'
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact ((div_le_iff₀ h).mp h').trans (by nlinarith [mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ n^2 by nlinarith) h.le])

theorem approx_scale {n d : ℕ} {D A B ε : ℝ}
    (hd : 1 ≤ D) (hb : 0 < B) (hε : 0 < ε)
    (hn : log (2*D) + d*log 2 ≤ (A-ε-d*(B+5*ε))*n^2) :
    ∃ Q : ℕ, 0 < Q ∧ exp ((B+5*ε)*n^2) ≤ Q ∧
      ∀ q : ℕ, 0 < q → q ≤ Q^d → log (2*q*D) ≤ (A-ε)*n^2 := by
  let X := (B+5*ε)*n^2
  let Q := ⌈exp X⌉₊
  have hQ : 0 < Q := Nat.ceil_pos.mpr (exp_pos _)
  have h1 : 1 ≤ exp X := one_le_exp_iff.mpr (by unfold X;positivity)
  have hu : (Q:ℝ) ≤ 2*exp X := by
    have hh : (Q:ℝ) < exp X+1 := Nat.ceil_lt_add_one (exp_pos X).le
    linarith
  refine ⟨Q,hQ,Nat.le_ceil _,fun q hq hq' ↦ ?_⟩
  have hc : (q:ℝ) ≤ (Q:ℝ)^d := by exact_mod_cast hq'
  have hD : 0 < D := by linarith
  calc
    log (2*q*D) ≤ log (2*D*(2*exp X)^d) := by
      rw [mul_right_comm]
      apply log_le_log (by positivity)
      exact mul_le_mul_of_nonneg_left (hc.trans (pow_le_pow_left₀ (by positivity) hu d)) (by positivity)
    _ ≤ _ := by
      rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by norm_num : (2:ℝ) ≠ 0) (exp_pos X).ne',log_exp]
      unfold X;linarith

end HigherLucas
