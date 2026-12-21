module

public import FormPrimes.Power.Witness

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset Real Filter Sieve
open scoped Classical Topology

variable {a : ℕ → ℤ} {b J : ℕ} {Z : ℝ}

def runTime (J : ℕ) (Z : ℝ) := 2*log Z * (J:ℝ)^2

theorem runTime_large (hj : 1 ≤ J) : Tendsto (runTime J) atTop atTop :=
  (tendsto_log_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2)).atTop_mul_const (by positivity)

theorem supports_cost (hj : 1 ≤ J) (hz : 0 < Z) (hl : 40*J ≤ Z) {E : Finset ℕ}
    (he : (E.card:ℝ) ≤ Z) :
    J*(E.card*(5*exp (-(runTime J Z/(J:ℝ)^2)))) ≤ 1/8 := by
  rw [runTime,mul_div_cancel_right₀ _ (by positivity),exp_neg,two_mul,exp_add,exp_log hz]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (by positivity))
    (Nat.cast_nonneg _)).trans ?_
  field_simp
  linarith

theorem support_bound (hb : 2 ≤ b) (ha : Bounded a) (hu : Unbounded (support a))
    (hw : AllWhole b (contribution a)) :
    ∃ (A : ℕ) (D : ℝ), 0 < A ∧ ∀ᶠ Z : ℝ in atTop, Z < ((hits (light a D) (Z^A)).card:ℝ) := by
  obtain ⟨m,r,ε,hm,hP,he,hgap⟩ := separate hb ha hu
  obtain ⟨C,hC⟩ := ha
  obtain ⟨J,hJ,hj⟩ := ((buffer C r.size he).and (eventually_ge_atTop m)).exists
  have h1 := hm.trans_le hj
  let G := 2*J + r.size*(J+1)^3
  let A := 200000*J^2
  refine ⟨A,ceiling r.size J,by unfold A; positivity,?_⟩
  have ht := runTime_large h1
  have hu' : Tendsto (fun Z => exp (runTime J Z)) atTop atTop := tendsto_exp_atTop.comp ht
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (40*J:ℝ),
    ht.eventually (eventually_ge_atTop 1),hu'.eventually (eventually_ge_atTop (modulus G:ℝ)),
    hu'.eventually (eventually_ge_atTop (J:ℝ))] with Z hz h40 ht' hW hlen
  apply lt_of_not_ge
  intro hS
  have hl : J ≤ length (runTime J Z) := by
    have h : exp (runTime J Z) ≤ exp (65536*runTime J Z) := exp_le_exp.mpr (by linarith)
    exact_mod_cast hlen.trans (h.trans (length_lb _))
  have hx : exp (100000*runTime J Z) ≤ Z^A := by
    rw [← exp_log (pow_pos hz A),log_pow,exp_le_exp,runTime]
    unfold A
    push_cast
    exact le_of_eq (by ring)
  have hf {d : ℕ → ℕ} {s : ℕ} := Sieve.compare (d:=d) (s:=s) hC hb hw r.size_pos h1 hJ ht' hW hl
    (Nat.le_add_right ..) (Nat.le_add_left ..) (supports_cost h1 hz h40 hS) hx
  have hg := no_lift r J
  obtain ⟨s,hs⟩ := r.tracks_second hP 0 (modulus_pos G)
  exact hgap J hj _ _ (r.matched hP hg)
    (hf (r.first_pos hP) (r.first_bound _) (r.tracks_first _ _))
    (hf (r.second_pos hP 0) (fun j => r.second_bound hP (no_lift r j) le_rfl) hs)

end PowerClasses
