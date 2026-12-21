module

public import FormPrimes.Power.Absorb
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset DirichletCharacter
open scoped Classical

abbrev DC := DirichletCharacter ℂ

/-- Represent each primitive character at its actual conductor, including level one. -/
structure Tone where
  level : ℕ
  pos : 0 < level
  χ : DC level
  prim : χ.IsPrimitive

namespace Tone

variable {m n d : ℕ}

def reduce [NeZero n] (χ : DC n) : Tone :=
  ⟨χ.conductor,Nat.pos_of_ne_zero (conductor_ne_zero χ),χ.primitiveCharacter,
    χ.primitiveCharacter_isPrimitive⟩

def lift (x : Tone) (h : x.level ∣ n) : DC n := changeLevel h x.χ

theorem lift_cond [NeZero n] (x : Tone) (h : x.level ∣ n) : (x.lift h).conductor = x.level :=
  (conductor_changeLevel _ h).trans x.prim

theorem recover [NeZero n] (χ : DC n) :
    (reduce χ).lift (conductor_dvd_level χ) = χ := changeLevel_primitiveCharacter χ

theorem reduce_inj [NeZero n] : Function.Injective (reduce (n:=n)) := by
  intro χ ψ he
  have hh : ∀ x y : Tone, x = y → ∀ (h : x.level ∣ n) (g : y.level ∣ n),
      x.lift h = y.lift g := by
    rintro x _ rfl _ _
    rfl
  exact (recover χ).symm.trans ((hh _ _ he _ _).trans (recover ψ))

theorem reduce_lift [NeZero n] (x : Tone) (h : x.level ∣ n) : reduce (x.lift h) = x := by
  suffices hh : ∀ y : Tone, y.level = x.level → ∀ hy : y.level ∣ n,
      y.lift hy = x.lift h → y = x from hh _ (lift_cond x h) _ (recover _)
  rcases x with ⟨l,hp,χ,hχ⟩
  rintro ⟨k,hk,ψ,hψ⟩ he hy he'
  change k = l at he
  subst k
  have : ψ = χ := changeLevel_injective h he'
  subst ψ
  rfl

theorem reduce_extend [NeZero m] [NeZero n] (χ : DC m) (h : m ∣ n) :
    reduce (changeLevel h χ) = reduce χ := by
  have hh : (reduce χ).level ∣ n := (conductor_dvd_level χ).trans h
  refine Eq.trans ?_ (reduce_lift (reduce χ) hh)
  congr 1
  unfold lift
  rw [changeLevel_trans _ (show (reduce χ).level ∣ m from conductor_dvd_level χ) h]
  exact congrArg (changeLevel h) (recover χ).symm

theorem cond_left (χ ψ : DC n) (h : Nat.Coprime χ.conductor ψ.conductor) :
    χ.conductor ∣ (χ * ψ).conductor := by
  have ht := conductor_mul_dvd_lcm_conductor (χ*ψ) ψ⁻¹
  rw [mul_inv_cancel_right,conductor_inv] at ht
  exact h.dvd_of_dvd_mul_right (ht.trans (Nat.lcm_dvd_mul ..))

theorem cond_mul (χ ψ : DC n) (h : Nat.Coprime χ.conductor ψ.conductor) :
    (χ * ψ).conductor = χ.conductor * ψ.conductor := by
  refine Nat.dvd_antisymm ((conductor_mul_dvd_lcm_conductor ..).trans (Nat.lcm_dvd_mul ..))
    (h.mul_dvd_of_dvd_of_dvd (cond_left χ ψ h) ?_)
  rw [mul_comm]
  exact cond_left ψ χ h.symm

theorem apply_extend (χ : DC m) (h : m ∣ n) {a : ℕ} (ha : a.Coprime n) :
    changeLevel h χ (a:ZMod n) = χ (a:ZMod m) := by
  simpa using changeLevel_eq_cast_of_dvd' χ h (a:=(a:ℤ)) ha.cast

theorem apply_pair (χ : DC m) (ψ : DC n) (a : ℕ) :
    (changeLevel (dvd_mul_right m n) χ * changeLevel (dvd_mul_left n m) ψ)
        (a : ZMod (m*n)) = χ a * ψ a := by
  by_cases h : a.Coprime (m*n)
  · rw [MulChar.mul_apply,apply_extend _ _ h,apply_extend _ _ h]
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h)]
  rw [Nat.coprime_mul_iff_right] at h
  rcases not_and_or.mp h with h1|h2
  · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp h1),zero_mul]
  rw [ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp h2),mul_zero]

end Tone
end PowerClasses
