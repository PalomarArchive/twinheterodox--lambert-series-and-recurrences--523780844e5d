module

public import FormPrimes.Power.LawSize

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular.Settings.Scale
open Real
variable {s : Settings} {x C y : ℝ} (g : s.Scale x)
include g

theorem last (he : (s.ell:ℝ) ≤ x) (hl : 2*(s.height+2) ≤ s.ell)
    (hs : 1 ≤ s.σ*s.Z) :
    2*(s.D:ℝ)*↑(s.ell^s.ell:ℕ)*(2*s.Z^s.height) ≤ s.σ*s.floor^s.ell := by
  have hx := g.pos
  have hn := g.n
  have hz := zero_lt_one.trans g.hz
  have h1 := Upper.num g.two
  have hZ : Upper x s.Z (10000000*s.n) := ⟨hz.le,g.value.ge⟩
  have ht := ((((h1.mul (Upper.nat g.degree)).mul ((Upper.nat he).pow s.ell)).mul
    (h1.mul (hZ.pow s.height))).mul hZ).mul (((Upper.unit hx.le).pow 2).pow s.ell)
  have hm : 1+1+1*s.ell+(1+10000000*s.n*s.height)+10000000*s.n+1*2*s.ell ≤
      10000000*s.n*s.ell := by
    nlinarith [Nat.mul_le_mul_left (10000000*s.n) hl,Nat.mul_le_mul_right s.ell hn]
  have hu := ht.le g.high.le hm
  rw [pow_mul _ (10000000*s.n),g.value] at hu
  have hv := hu.trans (pow_le_pow_left₀ hz.le g.ratio s.ell)
  rw [mul_pow (x^2) s.floor] at hv
  have hh := (mul_le_mul_iff_left₀ (pow_pos (pow_pos hx 2) s.ell)).mp
    (hv.trans_eq (mul_comm ..))
  rw [Nat.cast_pow]
  apply (mul_le_mul_iff_left₀ hz).mp
  refine hh.trans ?_
  rw [mul_right_comm s.σ]
  exact le_mul_of_one_le_left (pow_nonneg g.floor_pos.le _) hs

theorem small_error (hy : 1 ≤ y) (hy' : y ≤ x) (hσ : s.σ = (y^4)⁻¹) :
    1 ≤ s.σ*s.Z := by
  rw [hσ,← div_eq_inv_mul,one_le_div (by positivity)]
  exact (pow_le_pow_left₀ (by positivity) hy' _).trans
    ((pow_le_pow_right₀ g.high.le (by have := g.n;omega : 4 ≤ 10000000*s.n)).trans_eq g.value)

omit g in
theorem loss_budget (hy : 1 ≤ y) (hσ : s.σ = (y^4)⁻¹) (he : (s.errors:ℝ) ≤ y)
    (ht : (s.nodes:ℝ)*16*s.J*exp (512*√s.time) ≤ y^3) :
    s.nodes * (4*(s.J:ℝ) * (s.errors*s.σ)) ≤ exp (-512*√s.time)/4 := by
  rw [hσ,neg_mul,exp_neg]
  refine le_trans (b:=s.nodes * (4*(s.J:ℝ) * (y*(y^4)⁻¹))) (by gcongr) ?_
  have := zero_lt_one.trans_le hy
  field_simp
  nlinarith

omit g in
theorem medium_size (hy : 1 ≤ y) (hσ : s.σ = (y^4)⁻¹) (hC : C ≤ y)
    (hb : 0 < s.B) (ha : s.a = ⌈s.B*y^5⌉₊^2) : C*s.B ≤ s.σ*√s.a := by
  rw [hσ,ha,Nat.cast_pow,sqrt_sq (Nat.cast_nonneg _),← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  refine le_trans ?_ (Nat.le_ceil _)
  rw [show s.B*y^5 = y*s.B*y^4 by ring]
  gcongr

end Modular.Settings.Scale

end PowerClasses
