module

public import LambertVariation.Majorant
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
noncomputable section
namespace LambertVariation.Mesh
open Finset Real Sieve
open scoped Classical BigOperators

structure Linear (I : Type) where
  c : ℤ
  a : I → ℤ

namespace Linear
variable {I : Type} [Fintype I] {p : ℕ} (f g : Linear I)

def value (x : I → ℕ) := f.c + ∑ i, f.a i * x i
def testAt (x : I → ℕ) := (f.value x).natAbs
def bitAt (p : ℕ) : Test I := fun x => event p (f.testAt x)

theorem cast_value (x : I → ℕ) (p : ℕ) :
    (f.value x : ZMod p) = (f.c:ZMod p) + ∑ i, (f.a i:ZMod p) * x i := by
  simp only [value,Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_natCast]

theorem bit_eq (x : I → ℕ) (p : ℕ) :
    f.bitAt p x = mark ((f.value x:ZMod p) = 0) := by
  rw [bitAt,event,testAt,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]

theorem bound (p : ℕ) : small (f.bitAt p) := by
  intro x
  exact ⟨mark_nn _,by rw [bit_eq,mark];split <;> norm_num⟩

theorem periodic (p : ℕ) : repeats p (f.bitAt p) := by
  intro x y h
  have he : (f.value x:ZMod p) = f.value y := by
    rw [cast_value,cast_value]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ =>
      congrArg (_ * ·) ((ZMod.natCast_eq_natCast_iff ..).mpr (h i)))
  rw [bit_eq,bit_eq,he]

section
variable [Fact (Nat.Prime p)]

theorem slide (x : I → Fin p) (i : I) (r : Fin p) :
    (f.value (point (x+Pi.single i r)):ZMod p) =
    (f.value (point x):ZMod p) + f.a i * (r.val:ZMod p) := by
  have he (j : I) : (↑(point (x + Pi.single i r) j):ZMod p) =
      (↑(point x j):ZMod p) + if i=j then (r.val:ZMod p) else 0 := by
    rw [point,point,Pi.add_apply,Fin.val_add,ZMod.natCast_mod,Nat.cast_add]
    by_cases h : i = j
    · subst j; rw [Pi.single_eq_same,ite_eq_left rfl]
    · rw [Pi.single_eq_of_ne (Ne.symm h),ite_eq_right h]
      simp
  rw [cast_value,cast_value]
  simp only [he,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,add_assoc]

theorem hit_avg (x : I → Fin p) (i : I) (hi : (f.a i:ZMod p) ≠ 0) :
    (𝔼 r : Fin p, f.bitAt p (point (x + Pi.single i r))) = density p := by
  let z := -(f.value (point x):ZMod p)/(f.a i:ZMod p)
  let a : Fin p := ⟨z.val,z.val_lt⟩
  have ha : (a.val:ZMod p) = z := ZMod.natCast_zmod_val z
  have he (r : Fin p) :
      f.bitAt p (point (x + Pi.single i r)) = if r = a then 1 else 0 := by
    rw [bit_eq,slide,mark]
    have h1 : (f.value (point x):ZMod p) + (f.a i:ZMod p)*r.val = 0 ↔ r = a := by
      rw [add_eq_zero_iff_neg_eq,mul_comm,← div_eq_iff hi]
      change z = _ ↔ _
      rw [← ha,ZMod.natCast_eq_natCast_iff,Nat.ModEq, Nat.mod_eq_of_lt a.isLt,
        Nat.mod_eq_of_lt r.isLt,eq_comm,Fin.val_inj]
    simp only [h1]
  simp only [he,Fintype.expect_eq_sum_div_card,sum_ite_eq',mem_univ,ite_true,Fintype.card_fin,density]

theorem hit_free (i : I) (hi : (f.a i:ZMod p) ≠ 0) (w : Test I)
    (hw : ∀ x : I → Fin p, ∀ r : Fin p, w (point (x + Pi.single i r)) = w (point x)) :
    mean p (f.bitAt p*w) = density p*mean p w := by
  have he (r : Fin p) :
      mean p (f.bitAt p*w) = 𝔼 x : I → Fin p,
        (f.bitAt p*w) (point (x + Pi.single i r)) :=
    Fintype.expect_equiv (Equiv.addRight (Pi.single i r)).symm _ _ fun x => by
      simp [Equiv.addRight]
  calc
    _ = 𝔼 r : Fin p, 𝔼 x : I → Fin p, (f.bitAt p*w) (point (x + Pi.single i r)) := by
      simp_rw [← he]
      exact (expect_const univ_nonempty _).symm
    _ = _ := by
      rw [expect_comm,mean,mul_expect]
      refine expect_congr rfl fun x _ => ?_
      simp only [Pi.mul_apply,hw,← expect_mul,hit_avg f x i hi]

theorem hit_one (i : I) (hi : (f.a i:ZMod p) ≠ 0) : mean p (f.bitAt p) = density p := by
  have hh := f.hit_free i hi 1 (fun _ _ => rfl)
  rw [mul_one,mean_one I (Fact.out : Nat.Prime p).pos,mul_one] at hh
  exact hh

theorem hit_two (i j : I) (hi : (f.a i:ZMod p) ≠ 0) (hz : g.a i = 0)
    (hj : (g.a j:ZMod p) ≠ 0) :
    mean p (f.bitAt p*g.bitAt p) = density p^2 := by
  rw [f.hit_free i hi,g.hit_one j hj,sq]
  intro x r
  rw [bit_eq,bit_eq,slide,hz,Int.cast_zero,zero_mul,add_zero]

end
end Linear
end LambertVariation.Mesh
