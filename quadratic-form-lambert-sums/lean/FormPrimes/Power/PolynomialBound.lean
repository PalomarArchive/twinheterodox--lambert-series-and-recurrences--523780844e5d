module

public import FormPrimes.Power.Brief

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular.Data
open Real Filter
variable {a : ℕ → ℤ} {b r : ℕ} {d : Data a b r} {J : ℕ} {B δ ε Z C : ℝ}

theorem short_errors (v : (brief J ε B δ Z).Range d (yard Z (r*b)))
    (ht : Tiny (depthAt J) δ) (hy : 16 ≤ pace δ Z)
    (hy' : pace δ Z ≤ yard Z (r*b)) (hc : B+1 ≤ pace δ Z)
    (hd : d.C ≤ pace δ Z) (hj : (J:ℝ)^7 ≤ pace δ Z)
    (hu : exp (512*√(log Z)) ≤ pace δ Z) :
    let s := (brief J ε B δ Z).run d
    s.SmallErrors (yard Z (r*b)) (pace δ Z) d.C ∧ s.Saves 1 := by
  intro s
  have hb : 1 ≤ B := v.budget
  have hm : 0 < J := v.design.pos
  have hv : 0 < depthAt J := by unfold depthAt;positivity
  obtain ⟨ha,hw⟩ := ht.pay (show 1 < Z from v.design.hz) hy hb hc hv
  have h1 : 2 ≤ pace δ Z := by linarith
  refine ⟨⟨h1,hy',Nat.floor_le (by linarith : 0 ≤ pace δ Z),rfl,rfl,Or.inr ha,v.total hy hj ?_,hd,
    hb,?_⟩,Settings.save_initial hw⟩
  · apply le_trans _ hu
    change exp (512*√(log Z/2)) ≤ _
    have hh : 40000 ≤ log Z := v.log
    gcongr
    linarith
  · have hp : Upper (yard Z (r*b)) B 1 := ⟨by linarith,by rw [pow_one];linarith⟩
    exact hp.weaken v.scale.high.le (by have : 2 ≤ s.n := v.design.n;omega)

theorem polynomial (d : Data a b r) (H : LargeSieve C) (hc : 1 ≤ C) :
    PolynomialSearch a r := by
  intro e he
  let ε := e/8
  have he' : 0 < ε := by unfold ε;positivity
  let B := 4*(250000/ε+2)+24
  have hb : 1 ≤ B := by
    have : 0 < 250000/ε := by positivity
    unfold B
    linarith
  have hcost : ∀ᶠ J : ℕ in atTop, (8*B)^2 ≤ (J:ℝ)^12 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((8*B)^2)),
      eventually_ge_atTop 1] with J hj hu
    exact hj.trans (le_self_pow₀ (by exact_mod_cast hu) (by decide))
  obtain ⟨J,hu,hv,hw⟩ := (d.ready.and (hcost.and (ample_room 12))).exists
  have hn : 0 < r*b := by have := d.n_large;omega
  obtain ⟨δ,hl,hδ⟩ := tiny (searchRate_pos hn) (depthAt J)
  have hm : 0 < J := by have := hu.large;omega
  have hk : 0 < d.mult*spanLength J 1 := by
    unfold mult spanLength
    have := d.period
    positivity
  refine ⟨↑(d.mult*spanLength J 1),δ,by positivity,hδ.pos,?_⟩
  have hg := pace_big hδ.pos
  filter_upwards [fixed_start hu hb hv hw he' δ,d.abundance,
    (yard_big hn).eventually (eventually_ge_atTop C),hg.eventually (eventually_ge_atTop 16),
    hg.eventually (eventually_ge_atTop (B+1)),hg.eventually (eventually_ge_atTop d.C),
    hg.eventually (eventually_ge_atTop ((J:ℝ)^7)),root_cost hδ.pos]
    with Z v ha hC hy hB hd hj hi
  have hz : 1 < Z := v.design.hz
  have ht := log_pos hz
  have hy' : pace δ Z ≤ yard Z (r*b) := by
    rw [← pace_yard,pace,pace,exp_le_exp];exact mul_le_mul_of_nonneg_right hl ht.le
  obtain ⟨h1,h2⟩ := short_errors v hδ hy hy' hB hd hj hi
  have h3 : ((brief J ε B δ Z).run d).Bottom := Or.inl ⟨ε,he',le_rfl,le_rfl⟩
  rw [Real.rpow_natCast]
  rw [← pace_rpow δ (by linarith : 0 < Z)]
  apply lt_of_lt_of_le (v.count hc hC h3 h1 h2 H ha le_rfl)
  change 4*(ε*Z/log Z) ≤ _
  rw [← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold ε;linarith)
    (by linarith)) ht.le
end Modular.Data
end PowerClasses
