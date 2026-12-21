module

public import FormPrimes.Power.Capacity

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular.Settings
open Real

structure Measure (s : Settings) (l : ℕ) (x : ℝ) : Prop where
  unit : x = yard s.Z s.n
  ratio : s.Z ≤ x^2*s.floor
  large : 8 ≤ x
  growth : (s.J:ℝ)^20 ≤ x
  degree : (s.D:ℝ) ≤ x
  d : Upper x s.d 2
  power : Upper x s.K 5
  H : (⌈16*log s.Z⌉₊:ℝ) ≤ x
  level : Upper x s.level 4
  start : 1 ≤ s.time
  end_time : s.time ≤ log s.Z/2
  test : 4*(l:ℝ)*log s.Z ≤ (s.N:ℝ)^2*s.time
  slots : 4*(s.nodes*(2*s.D)) ≤ s.N
  cost : (8*s.B)^2 ≤ s.N
  budget : 1 ≤ s.B
  fits : (s.N:ℝ) ≤ room s.J
  tol : Tolerates s.D s.power s.J

namespace Design
variable {s : Settings} {r l : ℕ} {x C : ℝ} (h : s.Design r l) (v : s.Measure l x)
include h v

theorem nat_size {i j : ℕ} (h1 : i ≤ s.J^j) (h2 : j ≤ 20) : (i:ℝ) ≤ x := by
  exact (Nat.cast_le.mpr (h1.trans (Nat.pow_le_pow_right h.pos h2))).trans
    (by rw [Nat.cast_pow];exact v.growth)

theorem size_J : (s.J:ℝ) ≤ x := h.nat_size v (le_of_eq (pow_one _).symm) (by decide)
theorem size_n : (s.n:ℝ) ≤ x := (Nat.cast_le.mpr h.nJ).trans (h.size_J v)
theorem size_H : Upper x s.H 6 := by
  rw [h.H,Nat.cast_mul]
  exact v.power.mul (Upper.nat v.H)

theorem measure : s.Scale x := by
  have hx : 2 ≤ x := by linarith [v.large]
  have h1 := one_lt_two.le.trans hx
  have hn := Upper.nat (h.size_n v)
  have hj := Upper.nat (h.size_J v)
  have hb := hn.mul hj
  have hh := h.size_H v
  have hm := h.nat_size v h.marks (by decide)
  refine ⟨h.z,h.n,v.large,v.unit,v.ratio,h.size_n v,hm,h.nat_size v h.height (by decide),
    ?_,v.degree,v.d,?_⟩
  · unfold budget
    push_cast
    exact (((Upper.nat hm).add ((Upper.num hx).mul v.d) hx).add
      ((((hj.succ hx).mul (hb.succ hx)).mul hh).mul v.power) hx).weaken h1 (by decide)
  · unfold Lines.cost
    push_cast
    exact ((hj.succ hx).mul ((hb.succ hx).mul
      ((hh.succ hx).mul (hb.add hb hx)))).weaken h1 (by decide)

theorem distribution (hc : 1 ≤ C) (hC : C ≤ x) (hb : s.Bottom) :
    s.Distribution C x⁻¹ (√s.Z)⁻¹ := by
  have g := h.measure v
  have hl := h.aux_len
  have he := h.ell_aux
  have hh := h.height_room
  have hj := h.minE
  have hp := h.pos
  have hs := h.level
  have hw := h.w
  have hk := h.k
  have hd := h.draws
  have ha : (s.aux:ℝ) ≤ x := h.nat_size v (le_of_eq h.aux) (by decide)
  refine ⟨g.floor_pos,h.log,?_,inv_pos.mpr g.pos,by positivity,hb,
    g.draws hc hC v.level (by omega) (by omega) hk (by omega),
    g.draws hc hC ((Upper.nat ha).weaken g.high.le (by decide)) (by omega) (by omega)
      hw (by omega)⟩
  rw [g.fourth_eq]
  exact (Upper.num g.two).le g.high.le (by have := g.n;omega)

theorem test : (s.W:ℝ)^2*exp (4096*s.time) ≤ s.Z^s.level := by
  have := h.hz0
  have hp : exp (4096*s.time) ≤ s.Z^2048 := by
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow]
    norm_num
    linarith [v.end_time]
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) h.width_high 2)
    hp (exp_pos _).le (by positivity))
  rw [← pow_mul,← pow_add,h.level]
  exact pow_le_pow_right₀ h.hz.le (by have := h.long;have := h.large;omega)

theorem test_log : Real.log ((s.W:ℝ)^2) ≤ (s.N:ℝ)^2*s.time := by
  have := h.width
  have ht := h.hz0
  apply le_trans _ v.test
  apply le_trans (Real.log_le_log (by positivity) (pow_le_pow_left₀
    (by positivity) h.width_high 2))
  rw [log_pow,log_pow]
  push_cast
  exact le_of_eq (by ring)

theorem space (hm : 0 < s.m) : s.Space := by
  have g := h.measure v
  have hl := h.pos
  have hh := h.long
  have hk := h.k
  have he := h.level
  have hw := h.w
  have hi := h.minE
  have ha := h.ell_aux
  have hu := h.large
  have hN := v.cost
  have hb := v.budget
  have ho : s.B ≤ (s.N:ℝ) := by nlinarith
  have hp : 1 ≤ s.N := by exact_mod_cast hb.trans ho
  have hy : (s.H:ℝ) < s.Z := by
    rw [← g.value];exact (h.size_H v).lt g.high (by have := g.n;omega)
  refine ⟨h.z,hm,h.many,h.window,hy,h.n,h.D,h.minD,by omega,by omega,g.excess,?_,
    h.starts,h.patch,h.scale hy,h.far hy,h.L.le,hp,v.slots,v.start,?_,v.cost,h.width,
    h.test v,h.test_log v,?_,v.fits,ho.trans v.fits,v.tol⟩
  · rw [← g.value];exact (Upper.nat v.degree).lt g.high (by have := g.n;omega)
  · rw [← Real.lt_log_iff_exp_lt h.hz0];linarith [h.log,v.end_time]
  · unfold room
    rw [Real.exp_le_exp,Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast (by omega : 324 ≤ s.J)
end Design
end Modular.Settings
end PowerClasses
