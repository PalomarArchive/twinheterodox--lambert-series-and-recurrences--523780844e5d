module

public import ReciprocalMass.Join

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real Filter Scale
open scoped Classical Topology

variable {a : ℕ → ℤ} {r : Record a} {t c η δ : ℝ} {J : ℕ}

theorem fall_exp (ht : 1 ≤ t) (hd : 0 < δ) (hd' : 1/δ ≤ t) (k : ℕ)
    (hj : 4*((k:ℝ)+1)*log t ≤ J) : t^k * exp (-(J:ℝ)/4) ≤ δ := by
  have ht' : 0 < t := by linarith
  have he : exp (k * log t) = t^k := by rw [exp_nat_mul, exp_log ht']
  rw [← he,← exp_add]
  refine (exp_le_exp.mpr (by linarith : k*log t + -(J:ℝ)/4 ≤ -log t)).trans ?_
  rw [exp_neg,exp_log ht',← one_div,div_le_iff₀ ht',mul_comm]
  exact (div_le_iff₀ hd).mp hd'

theorem inner_radius (ht : 1000 ≤ t) : (⌈10*t⌉₊:ℝ) ≤ radius (t/2)/2 := by
  have h : (⌈10*t⌉₊:ℝ) < 10*t+1 := Nat.ceil_lt_add_one (by linarith)
  have h₁ := add_one_le_exp (t/4)
  have h₂ : 20*t+2 ≤ exp (t/2) := by
    rw [show t/2 = t/4+t/4 by ring,exp_add]
    nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ t/4+1) h₁]
  unfold radius
  linarith [add_one_le_exp (exp (t/2))]

theorem big_floor :
    ∀ᶠ t : ℝ in atTop, t/200000 ≤ (⌊t/100000⌋₊:ℝ) ∧
      60000*t ≤ (⌊t/100000⌋₊:ℝ)*log ⌊t/100000⌋₊ := by
  filter_upwards [eventually_ge_atTop 200000,
    eventually_ge_atTop (200000*exp 12000000000)] with t ht hh
  have h : t/200000 ≤ (⌊t/100000⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (t/100000)]
  have hl : 12000000000 ≤ log ⌊t/100000⌋₊ := by
    rw [le_log_iff_exp_le (by linarith)]
    linarith
  exact ⟨h,by linarith [mul_le_mul h hl (by norm_num) (by positivity)]⟩

theorem margin_bill (c : ℝ) :
    ∀ᶠ t : ℝ in atTop, width t + log (2*t) ≤ t/4 ∧
      ∀ j : ℕ, (j:ℝ) ≤ (c+1)*log t → 2*j*(30+9*log (2*t)) ≤ t/100 := by
  filter_upwards [negligible 2 (100*(c+1)) (by norm_num : (0:ℝ) < 1/100),
    negligible 1 12 (by norm_num : (0:ℝ) < 1/4),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with t hh h hl ht
  have hlog : log (2*t) ≤ 2*log t := by
    rw [log_mul (by norm_num) ht.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨by unfold width; rw [pow_one] at h; linarith,?_⟩
  intro j hj
  have hu : 30+9*log (2*t) ≤ 50*log t := by linarith
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*(j:ℝ))).trans ?_
  linarith [mul_le_mul_of_nonneg_right hj (by linarith : 0 ≤ log t)]

theorem small_cost (ht : 0 < t) (hl : 1 ≤ log t) (hc : 1 ≤ c) (he : 0 < η)
    (he₁ : η ≤ δ/160) (he₂ : η ≤ 1/(1024*r.rate*(c+1)))
    (hj : (J:ℝ) ≤ (c+1)*log t) :
    r.rate*J*(η*t/log t) ≤ t/1024 ∧ 16*(η*t/log t)/t ≤ δ ∧
      16*(η*t/log t)/t*width t ≤ δ := by
  have hr := r.rate_pos
  have hl' : 0 < log t := by linarith
  have hp : 0 < c+1 := by linarith
  have hw : 16*(η*t/log t)/t*width t ≤ δ := by
    unfold width
    field_simp
    linarith
  refine ⟨?_,(le_mul_of_one_le_right (by positivity)
    (by unfold width; linarith : 1 ≤ width t)).trans hw,hw⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hr.le)
    (by positivity : 0 ≤ η*t/log t)).trans ?_
  have h := (le_div_iff₀ (by positivity)).mp he₂
  field_simp
  linarith

end ReciprocalMass.Sieve
