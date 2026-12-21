module

public import FormPrimes.Power.CleanSample

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular

abbrev Index := Bool × ℕ × ℕ

def indices (J n : ℕ) := (univ : Finset Bool) ×ˢ Iic J ×ˢ Iic (n*J)

theorem indices_card (J n : ℕ) : (indices J n).card = 2*((J+1)*(n*J+1)) := by
  simp [indices]

theorem idx {J n : ℕ} {x : Index} :
    x ∈ indices J n ↔ x.2.1 ≤ J ∧ x.2.2 ≤ n*J := by simp [indices]

def tail (m J : ℕ) (x : Index) (i : ℕ) :=
  4*J < i ∨ x.2.1 = m ∧ x.2.2 = 0 ∧ J < i

structure Pattern (D m n J H t v : ℕ) where
  coef : Bool → ℕ
  live : ∀ s, 0 < coef s
  start : 0 < t
  multiplier : 0 < v
  degree : 0 < D
  L : ℕ
  time : ℝ
  large : 1 ≤ L
  timed : 1 ≤ time
  enough : 4*((indices J n).card*(2*D)) ≤ L

namespace Pattern
variable {D m n J H t v u i j e : ℕ} (A : Pattern D m n J H t v)

def z (s : Bool) (u : ℕ) := t*A.coef s*u^D

def row (x : Index) (i : ℕ) : RowPoly D where
  lead := t*(A.coef x.1*v^x.2.2)
  constant := location 0 v m x.2.1 i x.2.2
  pos := Nat.mul_pos A.start (Nat.mul_pos (A.live _) (pow_pos A.multiplier _))

def screen : Screening Index D where
  keys := indices J n
  row := A.row
  H := H
  L := A.L
  t := A.time
  pos := A.degree
  time := A.timed
  large := A.large
  enough := A.enough

theorem value (s : Bool) (hz : m ≤ A.z s u) (j i e : ℕ) :
    (A.row (s,j,e) i).value u = ((startAt (A.z s u) v m j e+i:ℕ):ℤ) := by
  rw [locate hz A.multiplier]
  simp only [row,RowPoly.value,z,location,Nat.cast_mul,Nat.cast_pow,Nat.cast_zero]
  ring

theorem abs_value (s : Bool) (hz : m ≤ A.z s u) (j i e : ℕ) :
    ((A.row (s,j,e) i).value u).natAbs = startAt (A.z s u) v m j e+i := by
  rw [A.value s hz,Int.natAbs_natCast]

theorem errors {M : ℕ} {E : Finset ℕ} (ha : A.screen.compatible E J M u)
    (s : Bool) (hz : m ≤ A.z s u) : avoidsErrors E n J m (A.z s u) v M := by
  intro j e i hj he hi hi' _ d hd hx
  apply ha (s,j,e) (idx.mpr ⟨hj,he⟩) i (mem_Icc.mpr ⟨hi,hi'⟩) d hd
  rwa [show A.screen.row = A.row by rfl,A.abs_value s hz]

def Sized (u L : ℕ) :=
  ∀ s, ∀ j ≤ J, ∀ e ≤ n*J, startAt (A.z s u) v m j e+H ≤ L

def Good (u : ℕ) :=
  ∀ x ∈ A.screen.keys, ∀ i ∈ Icc 1 A.screen.H, tail m J x i →
    (((A.screen.row x i).value u).natAbs.divisors.card:ℝ) ≤ (5/4:ℝ)^i

theorem bound (h : A.Good u) (s : Bool) (hz : m ≤ A.z s u)
    (hj : j ≤ J) (he : e ≤ n*J) (hi : i ≤ H) (hp : tail m J (s,j,e) i) :
    ((startAt (A.z s u) v m j e+i).divisors.card:ℝ) ≤ (5/4:ℝ)^i := by
  have hi' : 1 ≤ i := by rcases hp with h|⟨_,_,h⟩ <;> omega
  rw [← A.abs_value s hz]
  exact h (s,j,e) (idx.mpr ⟨hj,he⟩) _ (mem_Icc.mpr ⟨hi',hi⟩) hp

end Pattern
end Modular

end PowerClasses
