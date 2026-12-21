module

public import FormPrimes.Power.LossSize

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular.Settings
open Real
variable {s : Settings} {x C y : ℝ}

structure SmallErrors (s : Settings) (x y C : ℝ) : Prop where
  growth : 2 ≤ y
  bounded : y ≤ x
  errors : (s.errors:ℝ) ≤ y
  saving : s.σ = (y^4)⁻¹
  threshold : s.a = ⌈s.B*y^5⌉₊^2
  depth : s.a ≤ s.depth ∨ log s.a ≤ s.time/(s.depth:ℝ)^2
  total : (s.nodes:ℝ)*16*s.J*exp (512*√s.time) ≤ y^3
  cost : C ≤ y
  budget : 1 ≤ s.B
  price : Upper x s.B (128*s.n)

theorem SmallErrors.range (h : s.SmallErrors x y C) (g : s.Scale x) :
    2 ≤ s.a ∧ (s.a:ℝ) ≤ s.Z := by
  have hy := h.growth
  have hy' := h.bounded
  have hn := g.n
  have hy0 : 0 < y := by linarith
  have hv : Upper x y 1 := ⟨hy0.le,by rwa [pow_one]⟩
  rw [h.threshold]
  constructor
  · have hw : 2 ≤ ⌈s.B*y^5⌉₊ := by
      apply Nat.cast_le (α:=ℝ) |>.mp
      rw [Nat.cast_ofNat]
      exact hy.trans ((le_self_pow₀ (by linarith) (by decide : (5:ℕ) ≠ 0)).trans
        ((le_mul_of_one_le_left (pow_nonneg hy0.le _) h.budget).trans (Nat.le_ceil _)))
    exact hw.trans (Nat.le_self_pow (by decide) _)
  rw [Nat.cast_pow]
  have hq := h.price.mul (hv.pow 5)
  refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.ceil_lt_add_one hq.nn).le _) ?_
  exact (((hq.succ g.two).pow 2).le g.high.le (j:=10000000*s.n) (by omega)).trans_eq g.value

theorem SmallErrors.loss (h : s.SmallErrors x y C) (g : s.Scale x)
    (he : (s.ell:ℝ) ≤ x) (hl : 2*(s.height+2) ≤ s.ell)
    (hf : 2*s.ell ≤ s.level) (hk : s.level ≤ s.k) (hv : 2 ≤ s.aux) :
    s.Loss C := by
  have hg := h.growth
  have hm : 1 ≤ y := by linarith
  have hb := zero_lt_one.trans_le h.budget
  have hZ := zero_lt_one.trans g.hz
  have hz : 2*s.Z ≤ s.Z^2 := by rw [sq];gcongr;exact g.z
  obtain ⟨ha,ha'⟩ := h.range g
  refine ⟨g.floor_pos,hb,by omega,?_,ha,?_,by rw [h.saving];positivity,
    Scale.medium_size hm h.saving h.cost hb h.threshold,
    g.last he hl (g.small_error hm h.bounded h.saving),
    Scale.loss_budget hm h.saving h.errors h.total,h.depth,
    hz.trans (pow_le_pow_right₀ g.hz.le hv),g.spare h.price⟩
  · refine (pow_le_pow_left₀ (by positivity) hz _).trans ?_
    rw [← pow_mul];exact pow_le_pow_right₀ g.hz.le hf
  exact (pow_le_pow_left₀ (by positivity) ha' _).trans (pow_le_pow_right₀ g.hz.le (by omega))

end Modular.Settings

end PowerClasses
