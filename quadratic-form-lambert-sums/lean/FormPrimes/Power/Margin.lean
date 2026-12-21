module

public import FormPrimes.Power.Scale

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular.Settings.Scale
open Real
variable {s : Settings} {x C : ℝ} (g : s.Scale x)
include g

theorem margin (hc : 1 ≤ C) (hC : C ≤ x) :
    s.Reserve C x⁻¹ (√s.Z) := by
  have h0 := g.pos
  have h1 := g.two
  have h2 := Upper.num h1
  have h3 : Upper x 4 1 := ⟨by norm_num,by rw [pow_one];linarith [g.large]⟩
  have h4 : Upper x C 1 := ⟨zero_le_one.trans hc,by rwa [pow_one]⟩
  have hG : Upper x s.strength 2 := by
    rw [strength,Nat.cast_mul,Nat.cast_ofNat]
    exact h3.mul (Upper.nat g.count)
  have hs := Upper.nat g.marks
  have hS : Upper x (√s.Z) (5000000*s.n) := ⟨sqrt_nonneg _,g.sqrt_eq.le⟩
  have hn := g.n
  refine ⟨by linarith [inv_le_one_of_one_le₀ g.high.le],
    by rw [g.sqrt_eq];exact one_le_pow₀ g.high.le,?_,(g.below g.budget (by omega)).le,?_,?_⟩
  · apply (mul_le_mul_iff_right₀ (show 0 < 2*x by positivity)).mp
    have hh := g.below ((h3.mul (Upper.unit g.pos.le)).mul g.budget) (by omega)
    convert hh.le using 1
    · ring
    · field_simp;ring
  · let y := 2*s.Z*(2*s.strength*s.marks)/s.floor
    have ha : Upper x y (1+2+(1+2+1)) := by
      have hy : y = 2*(s.Z/s.floor)*(2*s.strength*s.marks) := by unfold y;ring
      rw [hy]
      exact (h2.mul g.ratio_bound).mul ((h2.mul hG).mul hs)
    have hb := (((h2.mul h4).mul (ha.pow (2*s.strength))).mul h3).mul
      ((h2.mul (Upper.unit h0.le)).pow (2*(2*s.strength)))
    have hh := hb.le g.high.le (j:=5000000*s.n) (by unfold strength;omega)
    rw [← g.sqrt_eq] at hh
    rw [show x⁻¹/2 = (2*x)⁻¹ by rw [mul_inv_rev,div_eq_mul_inv],inv_pow,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr ((le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
      (by convert hh using 1;unfold y;ring))
  rw [Nat.cast_mul]
  exact g.below (hs.add (((h2.mul (hs.succ h1)).mul (hG.mul hs)).mul hS) h1) (by omega)

end Modular.Settings.Scale

end PowerClasses
