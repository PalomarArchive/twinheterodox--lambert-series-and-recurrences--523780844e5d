module

public import PrimePairs.Inner

@[expose] public section
noncomputable section
namespace PrimePairs.Outer
open Finset
variable {A B H K J R : ℕ}

def u (_ : ℕ) (z : Fin (4*B)) := z.val
def v (A t : ℕ) (z : Fin (4*B)) :=
  (4*B-z.val)*(t+A*(4*B+z.val)) + 2*B*A*z.val

def digit (A h t : ℕ) (z : Fin (4*B)) := h * z.val + v A t z

theorem identity (A h t : ℕ) (z : Fin (4*B)) :
    digit A h t z + z.val*(t+A*z.val) =
      4*B*(t+A*(4*B)) + z.val*(h+2*B*A) := by
  unfold digit v
  have h₁ : 4*B-z.val+z.val = 4*B := Nat.sub_add_cancel z.isLt.le
  have h₂ := congrArg (fun x : ℕ => x * (t + A*(4*B+z.val))) h₁
  change (4*B-z.val+z.val)*(t+A*(4*B+z.val)) = _ at h₂
  nlinarith only [h₂]

theorem reflect {e : ℕ} (A t : ℕ) (x y : Fin (4*B))
    (he : x.val + y.val = 2*B+e) :
    digit A (t+A*e) t x = digit A (t+A*e) t y := by
  have h := congrArg (fun z : ℕ => z*A) he
  change (x.val+y.val)*A = (2*B+e)*A at h
  nlinarith only [identity A (t+A*e) t x,identity A (t+A*e) t y,
    congrArg (fun z => z*x.val) h,congrArg (fun z => z*y.val) h]

theorem compressed (A t : ℕ) {e : ℕ} (he : e ≤ B) :
    4*(univ.image (digit (B:=B) A (t+A*e) t)).card ≤ 3*Fintype.card (Fin (4*B)) := by
  let f := digit (B:=B) A (t+A*e) t
  let S : Finset (Fin (4*B)) := univ.filter (fun i => B ≤ i.val)
  have cover : univ.image f ⊆ S.image f := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    by_cases h : B ≤ i.val
    · exact mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,h⟩)
    let j : Fin (4*B) := ⟨2*B+e-i.val,by omega⟩
    have hj : B ≤ j.val := by dsimp [j];omega
    refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,reflect A t j i ?_⟩
    dsimp [j]
    omega
  have hcard : S.card ≤ 3*B := by
    have hc : S.image Fin.val ⊆ Ico B (4*B) := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_Ico.mpr ⟨(mem_filter.mp hi).2,i.isLt⟩
    have h := card_le_card hc
    rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at h
    omega
  have hl := (card_le_card cover).trans (card_image_le.trans hcard)
  rw [Fintype.card_fin]
  change 4*(univ.image f).card ≤ 3*(4*B)
  omega

theorem unique (A B t k e : ℕ) (ht : t < k) (hk : k < A) :
    Function.Injective (digit (B:=B) A (k+A*e) t) := by
  intro x y he
  have hx := identity A (k+A*e) t x
  have hy := identity A (k+A*e) t y
  rw [he] at hx
  have h : ((x.val:ℤ)-y.val) *
      ((k:ℤ)-t + A*((e:ℤ)+2*B-x.val-y.val)) = 0 := by
    have hz := congrArg (fun n : ℕ => (n:ℤ)) hx
    have hw := congrArg (fun n : ℕ => (n:ℤ)) hy
    push_cast at hz hw
    nlinarith only [hz,hw]
  rcases mul_eq_zero.mp h with hz | hz
  · exact Fin.ext (by omega)
  have hd : (A:ℤ) ∣ (k:ℤ)-t := ⟨-((e:ℤ)+2*B-x.val-y.val),by linarith⟩
  have hl := Int.le_of_dvd (by omega : (0:ℤ) < (k:ℤ)-t) hd
  omega

end PrimePairs.Outer
