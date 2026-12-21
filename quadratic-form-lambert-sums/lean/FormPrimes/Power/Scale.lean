module

public import FormPrimes.Power.Upper

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular.Settings
open Real

structure Scale (s : Settings) (x : ℝ) : Prop where
  z : 2 ≤ s.Z
  n : 2 ≤ s.n
  large : 8 ≤ x
  unit : x = yard s.Z s.n
  ratio : s.Z ≤ x^2*s.floor
  count : (s.n:ℝ) ≤ x
  marks : (s.marks:ℝ) ≤ x
  height : (s.height:ℝ) ≤ x
  budget : Upper x s.budget 40
  degree : (s.D:ℝ) ≤ x
  length : Upper x s.d 2
  cost : Upper x (Lines.cost s.J (s.n*s.J) s.H) 32

namespace Scale
variable {s : Settings} {x : ℝ} (g : s.Scale x)
include g

theorem two : 2 ≤ x := by linarith [g.large]
theorem high : 1 < x := one_lt_two.trans_le g.two
theorem pos : 0 < x := zero_lt_one.trans g.high
theorem hz : 1 < s.Z := one_lt_two.trans_le g.z
theorem npos : 0 < s.n := zero_lt_two.trans_le g.n

theorem value : x^(10000000*s.n) = s.Z := by
  rw [g.unit,yard_size (zero_lt_one.trans g.hz) g.npos]

theorem fourth_eq : fourth s.Z = x^(125*s.n) := by rw [g.unit,yard_fourth g.npos]

theorem sqrt_eq : √s.Z = x^(5000000*s.n) := by
  rw [g.unit,yard_sqrt (zero_lt_one.trans g.hz) g.npos]

theorem floor_pos : 0 < s.floor := by
  exact pos_of_mul_pos_right ((zero_lt_one.trans g.hz).trans_le g.ratio) (sq_nonneg x)

theorem ratio_bound : Upper x (s.Z/s.floor) 2 :=
  ⟨div_nonneg (zero_lt_one.trans g.hz).le g.floor_pos.le,
    (div_le_iff₀ g.floor_pos).mpr g.ratio⟩

theorem below {j : ℕ} {y : ℝ} (b : Upper x y j) (h : j+2 < 10000000*s.n) : y < s.floor := by
  apply (mul_lt_mul_iff_right₀ (pow_pos g.pos 2)).mp
  have hh := (b.mul ((Upper.unit g.pos.le).pow 2)).lt g.high h
  rw [g.value,mul_comm y] at hh
  exact hh.trans_le g.ratio

theorem ample : 2*s.d*√s.Z ≤ s.floor := by
  have hx : Upper x (√s.Z) (5000000*s.n) := ⟨sqrt_nonneg _,g.sqrt_eq.le⟩
  exact (g.below (((Upper.num g.two).mul g.length).mul hx) (by have := g.n;omega)).le

theorem excess : (Lines.expense s.D s.J (s.n*s.J) s.H:ℝ) < s.Z := by
  unfold Lines.expense
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  have hh : (s.n*s.J:ℕ) ≤ Lines.cost s.J (s.n*s.J) s.H := by
    unfold Lines.cost
    exact (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < s.H+1)).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < s.n*s.J+1)).trans
        (Nat.le_mul_of_pos_left _ (by omega))))
  have hb : Upper x (↑(s.n*s.J:ℕ):ℝ) 32 :=
    ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr hh).trans g.cost.bound⟩
  have ha : Upper x 4 1 := ⟨by norm_num,by rw [pow_one];linarith [g.large]⟩
  have hy := (ha.mul (((Upper.num g.two).mul ((Upper.nat g.degree).mul hb)).pow 4)).mul
    (g.cost.succ g.two)
  exact (hy.lt g.high (j:=10000000*s.n) (by have := g.n;omega)).trans_eq g.value

theorem spare (h : Upper x s.B (128*s.n)) :
    (2*s.d:ℝ) * Lines.cost s.J (s.n*s.J) s.H * s.B * 2 < √s.Z := by
  rw [g.sqrt_eq]
  exact (((((Upper.num g.two).mul g.length).mul g.cost).mul h).mul
    (Upper.num g.two)).lt g.high (by have := g.n;omega)

end Scale
end Modular.Settings

end PowerClasses
