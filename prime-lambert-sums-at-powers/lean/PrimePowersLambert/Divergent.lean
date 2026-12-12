module

public import PrimePowersLambert.Contradiction

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset Filter

theorem size_choice (D : ℕ) (J r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/2) :
    ∃ g : ℕ, D ≤ g ∧ J*r^(4*g) ≤ 1/16 ∧
      budget r J g * (1+4*((50*g:ℕ):ℝ)) < 1/1000 ∧
      (12:ℝ)^g * J * (24+4*g)*r^(4*g) ≤ 1/1000 := by
  have hu : (12:ℝ)*r^4 < 1 := by nlinarith [pow_le_pow_left₀ hr.le hr' 4]
  have hv : (12:ℝ)*r^8 < 1 := by nlinarith [pow_le_pow_left₀ hr.le hr' 8]
  have hw : r^4 < 1 := by linarith
  have h₁ : Tendsto (fun g : ℕ => J*r^(4*g)) atTop (nhds 0) := by
    simpa only [pow_mul,mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hw).const_mul J
  have h₂ : Tendsto (fun g : ℕ => budget r J g * (1+4*((50*g:ℕ):ℝ))) atTop (nhds 0) := by
    have hx := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity) hv
    have hy := tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity) hv
    have hh := (hx.add (hy.const_mul 200)).const_mul (12*J^2)
    simp only [mul_zero,add_zero] at hh
    apply hh.congr'
    filter_upwards with g
    unfold budget
    push_cast
    simp only [← pow_mul, mul_pow]
    ring
  have h₃ : Tendsto (fun g : ℕ => (12:ℝ)^g*J*(24+4*g)*r^(4*g)) atTop (nhds 0) := by
    have hx := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hu
    have hy := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity) hu
    have hh := ((hx.const_mul 24).add (hy.const_mul 4)).const_mul J
    simp only [mul_zero,add_zero] at hh
    apply hh.congr'
    filter_upwards with g
    simp only [mul_pow,← pow_mul];ring
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop D,h₁.eventually_lt_const (by norm_num : (0:ℝ)<1/16),
    h₂.eventually_lt_const (by norm_num : (0:ℝ)<1/1000),
    h₃.eventually_lt_const (by norm_num : (0:ℝ)<1/1000)] with g hD ha hb hc
  exact ⟨hD,ha.le,hb,hc.le⟩

theorem integral_cost (D b : ℕ) (r J : ℝ) (c : ℕ → ℕ → ℤ) (hc : Regular D J c)
    (hr : 0 < r) (hr' : r ≤ 1/2) (hbr : (b:ℝ)*r = 1) (h : whole (tail r c 0)) :
    Summable (cost c) := by
  by_contra hi
  obtain ⟨g,hg,hs,hb,he⟩ := size_choice D J r hr hr'
  obtain ⟨A,U,x,S,hp⟩ := design g D (hc.1.trans_le hg) hc.1 hg
  obtain ⟨R,hR,hl,hu,ha,hsep⟩ := window g D A U x S r J c hc hr (by linarith) hg hp hi hs hb
  exact contradiction_at hp hu hl hR hc r hr hr' ha he
    (propagate D b r J c hc hr (by linarith) hbr h) hsep

end PrimePowersLambert
