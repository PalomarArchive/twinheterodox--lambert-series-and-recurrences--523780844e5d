module

public import SignedPairs.Inner

@[expose] public section
noncomputable section
namespace SignedPairs
open Finset

def offset (R A a j z : ℕ) := (j*a + (4*R-1)*A)*(4*R-1-z) + A*z^2

def line (R A a j h z : ℕ) := offset R A a j z + h*z

variable {R A a j h : ℕ}

theorem reflect {z e : ℕ} (hz : z < R) (he : e < R) (hh : h = j*a+A*e) :
    ∃ y, R ≤ y ∧ y < 4*R ∧ line R A a j h z = line R A a j h y := by
  let y := (4*R-1) - (e+z)
  have hy : (4*R-1) = y + e + z := by unfold y; omega
  refine ⟨y,by omega,by omega,?_⟩
  unfold line offset
  rw [hh,hy,show y+e+z-z=y+e by omega,show y+e+z-y=e+z by omega]
  ring

theorem few {e : ℕ} (he : e < R) (hh : h = j*a+A*e) :
    #(univ.image fun z : Fin (4*R) => line R A a j h z) ≤ 3*R := by
  have hi : (univ.image fun z : Fin (4*R) => line R A a j h z) ⊆
      (Ico R (4*R)).image (line R A a j h) := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    rcases lt_or_ge z.val R with hz|hz
    · obtain ⟨y,hy,hl,hv⟩ := reflect hz he hh
      exact mem_image.mpr ⟨y,mem_Ico.mpr ⟨hy,hl⟩,hv.symm⟩
    exact mem_image_of_mem _ (mem_Ico.mpr ⟨hz,z.isLt⟩)
  refine (card_le_card hi).trans (card_image_le.trans ?_)
  rw [Nat.card_Ico];omega

theorem separated (ha : (4*R-1)*A < a) (hh : (j+1)*a ≤ h) :
    Function.Injective (fun z : Fin (4*R) => line R A a j h z) := by
  apply StrictMono.injective
  intro u v huv
  have hs : u.val < v.val := huv
  have hu := u.isLt
  have hv := v.isLt
  let D := j*a+(4*R-1)*A
  have lt : D < h := by unfold D;rw [Nat.succ_mul] at hh; omega
  have eq (z : ℕ) (hz : z < 4*R) : line R A a j h z + D*z =
      D*(4*R-1) + A*z^2 + h*z := by
    change D*(4*R-1-z)+A*z^2+h*z+D*z=_
    rw [show D*(4*R-1)=D*(4*R-1-z)+D*z by rw [← mul_add];congr 1;omega]
    ring
  have ht : D * (v.val-u.val) < h * (v.val-u.val) :=
    Nat.mul_lt_mul_of_pos_right lt (by omega)
  rw [Nat.mul_sub,Nat.mul_sub] at ht
  have hu' := Nat.mul_le_mul_left D hs.le
  have hv' := Nat.mul_le_mul_left h hs.le
  have hp := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hs.le 2)
  have eu := eq _ hu
  have ev := eq _ hv
  dsimp only
  omega

end SignedPairs
