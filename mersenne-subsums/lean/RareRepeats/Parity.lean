module

public import RareRepeats.Ordinary

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

def EvenDen (x : ℝ) := Rational x ∧ ¬OddDen x

namespace EvenDen
variable {x y : ℝ}

theorem of_rat (z : ℚ) (hz : Even z.den) : EvenDen z := by
  have hn : 0 < z.den := z.den_pos
  refine ⟨⟨z.den,hn,z.num,?_⟩,?_⟩
  · rw [Rat.cast_def]
    field_simp
  rintro ⟨n,ho,a,ha⟩
  have hp := ho.pos
  have he : z = Rat.divInt a n := by
    apply Rat.cast_injective (α:=ℝ)
    rw [Rat.divInt_eq_div]
    push_cast
    rw [eq_div_iff (by positivity),mul_comm,ha]
  have hd := Rat.den_dvd a (n:ℤ)
  rw [←he,Int.natCast_dvd_natCast] at hd
  exact (Nat.not_even_iff_odd.mpr ho) (hz.trans_dvd hd)

theorem ne (hx : EvenDen x) (hy : OddDen y) : x ≠ y := fun h => hx.2 (h.symm ▸ hy)

theorem sub (hx : EvenDen x) (hy : OddDen y) : EvenDen (x-y) :=
  ⟨hx.1.sub hy.rational,fun h => hx.2 (by simpa using h.add hy)⟩

theorem add (hx : EvenDen x) (hy : OddDen y) : EvenDen (x+y) := by
  simpa using hx.sub hy.neg

theorem neg (hx : EvenDen x) : EvenDen (-x) :=
  ⟨hx.1.neg,fun h => hx.2 (by simpa using h.neg)⟩

theorem nonzero (hx : EvenDen x) : x ≠ 0 := hx.ne OddDen.zero

theorem mass (hx : EvenDen x) (ho : ThinObstruction) {a : ℕ → Bool} (he : subsum a = x) :
    ¬Thin a := by
  subst x
  exact fun ht => hx.2 ((ho a ht).1 hx.1)
end EvenDen
end RareRepeats
