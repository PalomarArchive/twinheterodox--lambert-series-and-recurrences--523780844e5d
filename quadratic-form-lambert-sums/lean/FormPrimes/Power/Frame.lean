module

public import FormPrimes.Power.PowerCost

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical

namespace Modular

variable {S T : Finset ℕ} {p n : ℕ}

theorem sep (hs : ∀ p ∈ S, Nat.Prime p) (ht : ∀ p ∈ T, Nat.Prime p)
    (h : Disjoint S T) : (packet S).Coprime (packet T) := by
  exact Nat.coprime_prod_left_iff.mpr fun p hp =>
    (hs p hp).coprime_iff_not_dvd.mpr fun hd =>
      disjoint_left.mp h hp ((packet_dvd ht (hs p hp)).mp hd)

theorem combine (h : Disjoint S T) : packet (S ∪ T) = packet S * packet T :=
  prod_union h

structure Frame (S : Finset ℕ) where
  I : Type
  finite : Fintype I
  tone : I → Tone
  main : I
  principal : (tone main).level = 1
  inj : Function.Injective tone
  divides : ∀ i, (tone i).level ∣ packet S

attribute [instance] Frame.finite
namespace Frame
open DirichletCharacter

def base : Frame ∅ where
  I := Unit
  finite := inferInstance
  tone _ := Tone.reduce (1 : DC 1)
  main := ()
  principal := eq_one_iff_conductor_eq_one.mp rfl
  inj := fun _ _ _ => Subsingleton.elim _ _
  divides _ := conductor_dvd_level (1 : DC 1) |>.trans (one_dvd _)

def single (p : ℕ) [NeZero p] : Frame {p} where
  I := DC p
  finite := inferInstance
  tone := Tone.reduce
  main := 1
  principal := eq_one_iff_conductor_eq_one.mp rfl
  inj := Tone.reduce_inj
  divides χ := (conductor_dvd_level χ).trans (by simp [packet])

variable (A : Frame S) (B : Frame T)

def pair (h : Disjoint S T) (g : (packet S).Coprime (packet T)) : Frame (S ∪ T) where
  I := A.I × B.I
  finite := inferInstance
  tone w := Tone.join (A.tone w.1) (B.tone w.2)
    ((g.of_dvd_left (A.divides _)).of_dvd_right (B.divides _))
  main := (A.main,B.main)
  principal := by
    change (A.tone A.main).level * (B.tone B.main).level = 1
    rw [A.principal,B.principal,one_mul]
  inj := by
    intro i j he
    have z := Tone.join_inj (g.of_dvd_left (A.divides i.1)) (g.of_dvd_left (A.divides j.1))
      (B.divides i.2) (B.divides j.2) he
    exact Prod.ext (A.inj z.1) (B.inj z.2)
  divides w := (mul_dvd_mul (A.divides w.1) (B.divides w.2)).trans (combine h).symm.dvd

theorem only {i : A.I} (h : (A.tone i).level = 1) : i = A.main := by
  have hh : ∀ x : Tone, x.level = 1 → x = Tone.reduce (1 : DC 1) := by
    intro x hx
    have d := hx.dvd
    have he : x.lift d = 1 := eq_one_iff_conductor_eq_one.mpr ((x.lift_cond d).trans hx)
    rw [← he,Tone.reduce_lift]
  exact A.inj ((hh _ h).trans (hh _ A.principal).symm)

theorem unit (n : ℕ) : (A.tone A.main).atNat n = 1 := by
  have h := A.principal
  let x := A.tone A.main
  have : NeZero x.level := ⟨x.pos.ne'⟩
  have e : x.χ = 1 := eq_one_iff_conductor_eq_one.mpr (Eq.trans x.prim h)
  have g : n.Coprime x.level := by rw [show x.level = 1 from h]; simp
  change x.χ n = 1
  rw [e,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr g)]

end Frame
end Modular

end PowerClasses
