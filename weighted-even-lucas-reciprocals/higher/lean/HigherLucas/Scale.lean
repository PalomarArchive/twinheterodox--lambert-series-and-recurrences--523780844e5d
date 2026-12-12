module

public import HigherLucas.Bounds

@[expose] public section
noncomputable section
namespace HigherLucas
open Real Filter Finset


def gap (c v z : ℝ) :=
  let H := (6-2*z^2)/π^2 + 2*v*z/3
  v*(1-2*v*z) - H*z - c*((1+4*v^2)/4 + H)

theorem rescale (c r X : ℝ) (hx : 0 < X) :
    gap c (r/X) X⁻¹ * X^3 = decay (X^2) r - c*X*cost (X^2) r := by
  unfold gap decay cost height
  dsimp
  field_simp

def optimum := √(π^2+24)/(2*π)

theorem optimum_pos : 0 < optimum := by unfold optimum; positivity

theorem at_optimum (c : ℝ) (hc : c < π/√(π^2+24)) : 0 < gap c optimum 0 := by
  have hu := optimum_pos
  have his : optimum^2 = 1/4+6/π^2 := by
    rw [optimum,div_pow,sq_sqrt (by positivity)]
    field_simp;ring
  have hk : 2 * optimum * c < 1 := by
    rw [optimum]
    field_simp
    rw [lt_div_iff₀ (by positivity : 0 < √(π^2+24))] at hc
    linarith
  have hg : gap c optimum 0 = optimum*(1-2*optimum*c) := by
    unfold gap; dsimp
    linear_combination c * his
  rw [hg]
  exact mul_pos hu (by linarith)

open scoped Topology

def scale (m : ℕ) := √((2:ℝ)*m+1)
def index (m : ℕ) := ⌊optimum*scale m⌋₊

theorem scale_pos (m : ℕ) : 0 < scale m := by unfold scale;positivity

theorem scale_top : Tendsto scale atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_atTop_mono (f := fun m : ℕ ↦ (m:ℝ))
    (g := fun m : ℕ ↦ 2*(m:ℝ)+1) (fun m ↦ by linarith [Nat.cast_nonneg (α:=ℝ) m])
    tendsto_natCast_atTop_atTop)

theorem top_product : Tendsto (fun m ↦ optimum*scale m) atTop atTop :=
  scale_top.const_mul_atTop optimum_pos

theorem floor_limit : Tendsto (fun m ↦ (index m:ℝ)/scale m) atTop (𝓝 optimum) := by
  have hh := (tendsto_nat_floor_div_atTop.comp top_product).mul_const optimum
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards with m
  change (index m:ℝ)/(optimum*scale m)*optimum = _
  have := optimum_pos
  have := scale_pos m
  field_simp

theorem asymp_gap (c : ℝ) (hc : c < π/√(π^2+24)) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ index m ∧ index m ≤ m ∧
      c*scale m * cost (2*m+1) (index m) < decay (2*m+1) (index m) := by
  have hg : Continuous (fun p : ℝ × ℝ ↦ gap c p.1 p.2) := by
    unfold gap;fun_prop
  have ht := (hg.tendsto (optimum,0)).comp
    (floor_limit.prodMk_nhds scale_top.inv_tendsto_atTop)
  have hj : Tendsto index atTop atTop := tendsto_nat_floor_atTop.comp top_product
  filter_upwards [ht.eventually (lt_mem_nhds (at_optimum c hc)),hj.eventually
    (eventually_ge_atTop 1),scale_top.eventually (eventually_gt_atTop (2*optimum))] with m hm hi hs
  have hp := scale_pos m
  have he : scale m ^ 2 = 2*(m:ℝ)+1 := sq_sqrt (by positivity)
  refine ⟨hi,?_,?_⟩
  · have hl : (index m:ℝ) ≤ optimum*scale m := Nat.floor_le (mul_pos optimum_pos hp).le
    have hu : 2*index m < 2*m+1 := by
      exact_mod_cast (show 2*(index m:ℝ) < 2*m+1 by nlinarith)
    omega
  · change 0 < gap c ((index m:ℝ)/scale m) (scale m)⁻¹ at hm
    have hh := mul_pos hm (pow_pos hp 3)
    rw [rescale _ _ _ hp, he] at hh
    exact sub_pos.mp hh

end HigherLucas
