module

public import FormPrimes.Power.Recipe

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular.Data.Plan
open Real
variable {a : ℕ → ℤ} {b r : ℕ} {d : Data a b r} {p : Plan} {x : ℝ}

structure Range (p : Plan) (d : Data a b r) (x : ℝ) : Prop where
  ready : d.Ready p.J
  z : 2 ≤ p.Z
  log : 40000 ≤ Real.log p.Z
  unit : x = yard p.Z (r*b)
  large : 8 ≤ x
  growth : (p.J:ℝ)^20 ≤ x
  H : (⌈16*Real.log p.Z⌉₊:ℝ) ≤ x
  q : (p.q:ℝ) ≤ x
  ratio : p.Z ≤ x^2*p.floor
  start : 1 ≤ p.time
  stop : p.time ≤ Real.log p.Z/2
  slots : p.J^12 ≤ p.N
  test : 4*(p.len:ℝ)*Real.log p.Z ≤ (p.N:ℝ)^2*p.time
  cost : (8*p.B)^2 ≤ p.N
  budget : 1 ≤ p.B
  fits : (p.N:ℝ) ≤ room p.J

namespace Range
variable (v : p.Range d x)
include v

theorem design : (p.run d).Design r p.len := p.design d v.ready v.z v.log

theorem small {i : ℕ} (hi : i ≤ 20) : (p.J:ℝ)^i ≤ x :=
  (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p.J from v.design.pos)) hi).trans v.growth

theorem J : (p.J:ℝ) ≤ x := by simpa only [pow_one] using v.small (i:=1) (by decide)

theorem length_d : Upper x (p.run d).d 2 := by
  change Upper x (↑(p.J^8+4*p.q:ℕ)) _
  push_cast
  refine ⟨by positivity,?_⟩
  nlinarith [v.small (i:=8) (by decide),v.q,v.large]

theorem length : Upper x p.len 3 := by
  change Upper x (↑(p.J^4*(p.run d).d:ℕ)) 3
  rw [Nat.cast_mul,Nat.cast_pow]
  exact (show Upper x ((p.J:ℝ)^4) 1 from ⟨by positivity,
    by rw [pow_one];exact v.small (by decide)⟩).mul v.length_d

theorem power : Upper x (p.run d).K 5 := by
  change Upper x (↑(d.mult*p.len:ℕ)) _
  rw [Nat.cast_mul]
  exact ((Upper.nat ((Nat.cast_le.mpr v.ready.M).trans v.J)).mul v.length).weaken
    (by linarith [v.large]) (by decide)

theorem slots_ok : 4*((p.run d).nodes*(2*d.degree)) ≤ p.N := by
  have hi : 4 ≤ p.J := le_trans (by decide) v.design.large
  have h2 : 2 ≤ p.J := by omega
  calc
    _ ≤ p.J*(p.J^6*(p.J*p.J)) :=
      Nat.mul_le_mul hi (Nat.mul_le_mul v.design.nodes (Nat.mul_le_mul h2 v.ready.D))
    _ = p.J^9 := by ring
    _ ≤ p.J^12 := Nat.pow_le_pow_right v.design.pos (by decide)
    _ ≤ _ := v.slots

theorem measure : (p.run d).Measure p.len x := by
  refine ⟨v.unit,v.ratio,v.large,v.growth,(Nat.cast_le.mpr v.ready.D).trans v.J,
    v.length_d,v.power,v.H,?_,v.start,v.stop,v.test,v.slots_ok,v.cost,v.budget,
    v.fits,v.ready.tol⟩
  change Upper x (↑(8*p.len:ℕ)) _
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (show Upper x 8 1 from ⟨by norm_num,by rw [pow_one];exact v.large⟩).mul v.length

theorem scale : (p.run d).Scale x := v.design.measure v.measure

theorem applicable {C : ℝ} (hc : 1 ≤ C) (hC : C ≤ x) (hb : (p.run d).Bottom)
    (he : (p.run d).SmallErrors x p.y d.C) (hs : (p.run d).Saves p.q) :
    (p.run d).Applicable d C x⁻¹ (√p.Z)⁻¹ (√p.Z) := by
  have h := v.design
  have g := v.scale
  have ht := h.ell_aux.trans h.aux_len
  have hj := h.minE
  have hw := h.ell_aux
  have hu := h.large
  have hl := h.level
  have hk := h.k
  have hh := h.height_room
  have hh' := h.nat_size v.measure (le_of_eq h.ell) (by decide)
  refine ⟨rfl,rfl,rfl,rfl,h.space v.measure d.center,
    he.loss g hh' (by omega) (by omega) (by omega) (by omega),
    h.distribution v.measure hc hC hb,g.margin hc hC,
    hs.matchable h.hz (p.matching d v.ready h) g.ample,v.ready.divisor,
    v.ready.lifting,v.ready.decay,he.errors.trans (he.bounded.trans ?_),h.search⟩
  rw [← g.value]
  exact (Upper.unit g.pos.le).le g.high.le (by have := g.n;omega)
end Range
end Modular.Data.Plan
end PowerClasses
