module

public import FormPrimes.Power.Measure

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular.Data
open Real Filter
variable {a : ℕ → ℤ} {b r : ℕ} (d : Data a b r)

def degree := r*b^d.m
def weightPower := 1024*(d.degree+d.A+1)
def mult := 2*d.weightPower+2*r
def spanLength (J q : ℕ) := J^4*(J^8+4*q)

include d in
theorem n_large : 2 ≤ r*b := by
  exact d.base.trans (Nat.le_mul_of_pos_left _ d.period)
theorem degree_pos : 0 < d.degree := Nat.mul_pos d.period (pow_pos (by have := d.base;omega) _)

structure Ready (J : ℕ) : Prop where
  large : 10000000000*(r*b) ≤ J
  m : 4*d.m ≤ J
  D : d.degree ≤ J
  A : d.A ≤ J
  M : d.mult ≤ J
  tol : Tolerates d.degree d.weightPower J
  divisor : d.R ≤ room J
  lifting : d.C' ≤ room J
  decay : d.N*(4/5:ℝ)^J*(1-4/5)⁻¹ < 1/2

theorem ready : ∀ᶠ J : ℕ in atTop, d.Ready J := by
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)).const_mul
      (d.N:ℝ)).mul_const ((1-4/5:ℝ)⁻¹)
  filter_upwards [eventually_ge_atTop (10000000000*(r*b)),eventually_ge_atTop (4*d.m),
    eventually_ge_atTop d.degree,eventually_ge_atTop d.A,eventually_ge_atTop d.mult,
    tolerates d.degree d.weightPower,room_big.eventually (eventually_ge_atTop d.R),
    room_big.eventually (eventually_ge_atTop d.C'),ht.eventually
      (gt_mem_nhds (by norm_num : d.N*0*(1-4/5:ℝ)⁻¹ < 1/2))] with J u v w i j k l m n
  exact ⟨u,v,w,i,j,k,l,m,n⟩

structure Plan where
  J : ℕ
  q : ℕ
  N : ℕ
  Z : ℝ
  time : ℝ
  B : ℝ
  floor : ℝ
  y : ℝ

namespace Plan
variable (p : Plan)
def len := spanLength p.J p.q
def run (d : Data a b r) : Settings where
  Z := p.Z
  m := d.m
  n := r*b
  D := d.degree
  J := p.J
  H := (d.mult*p.len)*⌈16*Real.log p.Z⌉₊
  L := ⌈p.Z^p.len⌉₊^d.weightPower
  A := d.A
  d := p.J^8+4*p.q
  k := 8*(8*p.len)
  w := 8*p.J^10
  N := p.N
  time := p.time
  W := ⌈p.Z^p.len⌉₊
  power := d.weightPower
  a := ⌈p.B*p.y^5⌉₊^2
  errors := ⌊p.y⌋₊
  σ := (p.y^4)⁻¹
  B := p.B
  ell := p.J^8
  level := 8*p.len
  aux := p.J^10
  floor := p.floor
  K := d.mult*p.len

theorem design (u : d.Ready p.J) (hz : 2 ≤ p.Z) (ht : 40000 ≤ log p.Z) :
    (p.run d).Design r p.len :=
  ⟨hz,ht,d.n_large,d.degree_pos,u.m,u.large,show r*b ≤ p.J by have := u.large;omega,
    Nat.le_add_right _ _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem matching (u : d.Ready p.J) (h : (p.run d).Design r p.len) :
    2*((p.run d).A+p.q+(p.run d).height) < (p.run d).d := by
  have hh := h.height_room
  have hj := h.large
  have ha : (p.run d).A ≤ (p.run d).J := u.A
  have he : 4*(p.run d).J ≤ (p.run d).ell := by
    rw [h.ell]
    exact (Nat.mul_le_mul_right _ (show 4 ≤ (p.run d).J by omega)).trans (by
      rw [← sq];exact Nat.pow_le_pow_right h.pos (by decide))
  change _ < (p.run d).ell + 4*p.q
  omega
end Plan
end Modular.Data
end PowerClasses
