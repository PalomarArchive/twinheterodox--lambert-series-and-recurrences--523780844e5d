module

public import ReciprocalMass.Choices

@[expose] public section
noncomputable section
namespace ReciprocalMass.Sieve
open Finset Real Filter Scale
open scoped Classical Topology

variable {a : ℕ → ℤ} (r : Record a) {δ : ℝ}

theorem realize (hd : 0 < δ) (k m : ℕ) :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧
      ∀ᶠ t : ℝ in atTop, ∃ B : Conditions r t K δ,
        m ≤ B.J ∧ B.P = t^k ∧ B.R = η*t/log t := by
  let c := 4*((k:ℝ)+1)
  have hc : 1 ≤ c := by unfold c; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hr := r.rate_pos
  have hs := r.size_pos
  have hpc : 0 < c := by linarith
  let K := (r.size:ℝ)*(c+2)^3
  let η := min (δ/160) (1/(1024*r.rate*(c+1)))
  have he : 0 < η := by unfold η; positivity
  refine ⟨K,η,by unfold K; positivity,he,?_⟩
  filter_upwards [eventually_ge_atTop 1000,eventually_ge_atTop (1/δ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop (m:ℝ)),
    big_floor, margin_bill c,negligible 1 (c+1) (by norm_num : (0:ℝ) < 1/400000),
    eventually_ge_atTop (400000*(r.t:ℝ)),eventually_ge_atTop (200000*(r.size:ℝ))]
    with t ht hd' hl hm hD hbill hsmall hsafe henough
  let J := ⌈c*log t⌉₊
  let D := ⌊t/100000⌋₊
  have ht' : 0 < t := by linarith
  have hl' : 0 < log t := by linarith
  have hj : c*log t ≤ J := Nat.le_ceil _
  have hj' : (J:ℝ) ≤ (c+1)*log t := by
    have h : (J:ℝ) < c*log t+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hjm : m ≤ J := by
    exact_mod_cast hm.trans ((le_mul_of_one_le_left hl'.le hc).trans hj)
  have hjt : (J:ℝ) ≤ t/400000 := by rw [pow_one] at hsmall; linarith
  have hdl : t/200000 ≤ (D:ℝ) := hD.1
  have hdu : (D:ℝ) ≤ t/100000 := Nat.floor_le (by positivity)
  obtain ⟨hcost,hlow,hw⟩ := small_cost (r := r) ht' hl hc he
    (min_le_left ..) (min_le_right ..) hj'
  have hcap : cap r.size J ≤ K*log t^3 := by
    unfold cap K
    rw [mul_assoc,← mul_pow]
    gcongr
    linarith
  let B : Conditions r t K δ := {
    J := J
    H := ⌈10*t⌉₊
    D := D
    P := t^k
    R := η*t/log t
    large := ht
    short := by linarith
    far := Nat.le_ceil _
    inside := inner_radius ht
    safe := by exact_mod_cast (by linarith : (r.t:ℝ)+J ≤ D)
    twice := by exact_mod_cast (by linarith : 2*(J:ℝ) ≤ D)
    enough := by exact_mod_cast (by linarith : (r.size:ℝ) ≤ D)
    small := hdu
    big := hD.2
    margin := hbill.1
    bill := hbill.2 J hj'
    power := one_le_pow₀ (by linarith)
    cost := hcost
    pos := by positivity
    low := hlow
    wide := hw
    fall := fall_exp (by linarith) hd hd' k hj
    product := hcap
  }
  exact ⟨B,hjm,rfl,rfl⟩

end ReciprocalMass.Sieve
