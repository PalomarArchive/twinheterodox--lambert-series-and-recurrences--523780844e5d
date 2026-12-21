module

public import FormPrimes.Power.Margin

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular.Settings.Scale
open Real
variable {s : Settings} {x C : ℝ} {k f : ℕ} (g : s.Scale x)
include g

theorem saving (hk : (10000000*s.n)*(2*(s.height+2)+s.height) ≤ k) :
    (s.Z^s.height+s.Z)^2*s.Z^s.height*(x⁻¹)^k ≤ 1 := by
  have hx := g.high
  have hz := g.hz
  have h₁ : s.Z^s.height+s.Z ≤ s.Z^(s.height+2) := by
    rw [pow_add]
    nlinarith [one_le_pow₀ (n:=s.height) hz.le,g.z,
      mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (n:=s.height) hz.le))
        (sub_nonneg.mpr (one_le_pow₀ (n:=2) hz.le))]
  rw [inv_pow,← div_eq_mul_inv,div_le_one (pow_pos g.pos _)]
  have h₂ := pow_le_pow_right₀ hx.le hk
  rw [pow_mul,g.value,pow_add,mul_comm 2,pow_mul] at h₂
  have := zero_lt_one.trans hz
  exact le_trans (by gcongr) h₂

theorem lift_size (hk : 8*f ≤ k) (hf : s.height ≤ f) :
    (s.Z^f)^2*s.Z^s.height*(√s.Z)⁻¹^k ≤ 1 := by
  have hz := zero_lt_one.trans g.hz
  have ht : 1 ≤ √s.Z := by rw [g.sqrt_eq];exact one_le_pow₀ g.high.le
  rw [inv_pow,← div_eq_mul_inv,div_le_one (by positivity),← pow_mul,← pow_add]
  convert pow_le_pow_right₀ ht (show 2*(f*2+s.height) ≤ k by omega) using 1
  rw [pow_mul,sq_sqrt hz.le]

theorem cost_size (hc : 1 ≤ C) (hC : C ≤ x) (hf : Upper x f 4) :
    2*C*(2*s.Z*(4*f)/s.floor)^4 ≤ fourth s.Z/2 := by
  have h2 := Upper.num g.two
  have h3 : Upper x 4 1 := ⟨by norm_num,by rw [pow_one];linarith [g.large]⟩
  have h4 : Upper x C 1 := ⟨zero_le_one.trans hc,by rwa [pow_one]⟩
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),g.fourth_eq,
    show 2*s.Z*(4*f)/s.floor = 2*(s.Z/s.floor)*(4*f) by ring]
  exact (((h2.mul h4).mul (((h2.mul g.ratio_bound).mul (h3.mul hf)).pow 4)).mul
    h2).le g.high.le (by have := g.n;omega)

theorem lift_error (hk : Upper x k 5) (hf : Upper x f 4) :
    2*k*((↑(f+s.height:ℕ):ℝ)/s.floor) ≤ (√s.Z)⁻¹ := by
  have hx := g.pos
  have hn := g.n
  have hS : Upper x (√s.Z) (5000000*s.n) := ⟨sqrt_nonneg _,g.sqrt_eq.le⟩
  have ht := g.below ((((Upper.num g.two).mul hk).mul
    (hf.add (Upper.nat g.height) g.two)).mul hS) (by omega)
  rw [Nat.cast_add,← mul_div_assoc,div_le_iff₀ g.floor_pos,← div_eq_inv_mul,
    le_div_iff₀ (by rw [g.sqrt_eq];positivity)]
  exact ht.le

theorem draws (hc : 1 ≤ C) (hC : C ≤ x) (hf : Upper x f 4) (ht : s.height ≤ f)
    (he : 1 ≤ f) (hk : k = 8*f) (hl : (10000000*s.n)*(2*(s.height+2)+s.height) ≤ k) :
    s.DrawScale C x⁻¹ (√s.Z)⁻¹ k f := by
  have hu : Upper x k 5 := by
    rw [hk,Nat.cast_mul,Nat.cast_ofNat]
    exact (show Upper x 8 1 from ⟨by norm_num,by rw [pow_one];exact g.large⟩).mul hf
  exact ⟨he,hk.ge,g.saving hl,g.lift_size hk.ge ht,g.cost_size hc hC hf,g.lift_error hu hf⟩

end Modular.Settings.Scale

end PowerClasses
