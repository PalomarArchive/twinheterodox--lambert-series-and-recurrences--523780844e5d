module

public import PrimePairs.Digits

@[expose] public section
noncomputable section
namespace PrimePairs

/-- Coordinates of the integer lines used for a change of variable. -/
structure ArrayData (ι : Type) where
  u : ι → ℕ
  v : ι → ℕ

namespace ArrayData
variable {ι : Type} (a : ArrayData ι)
def proj (h : ℕ) (i : ι) := h * a.u i + a.v i
def den (A : ℕ) (i : ι) := 1 + A * a.u i
def off (A : ℕ) (i : ι) := A * a.v i
def shift (A h : ℕ) (i : ι) := h + A * a.proj h i

theorem affine (A h : ℕ) (i : ι) :
    a.shift A h i = h*a.den A i + a.off A i := by
  unfold shift proj den off
  ring

theorem pos (A : ℕ) (i : ι) : 0 < a.den A i := Nat.add_pos_left (by decide) _

theorem mod_step (A h : ℕ) (i : ι) : a.shift A h i ≡ h [MOD A] := by
  simp [Nat.ModEq,shift,Nat.add_mul_mod_self_left]

theorem shift_image [Fintype ι] (A h : ℕ) :
    (Finset.univ.image (a.shift A h)).card ≤ (Finset.univ.image (a.proj h)).card := by
  have hle := Finset.card_image_le (s:=Finset.univ.image (a.proj h)) (f:=fun z => h+A*z)
  rw [Finset.image_image] at hle
  exact hle

end ArrayData

namespace Inner
open Finset
variable {K J H : ℕ}

def u (_ : ℕ) (x : Bool) : ℕ := if x then 1 else 0
def v (t : ℕ) (x : Bool) : ℕ := if x then 0 else t
def digit (k t : ℕ) (x : Bool) : ℕ := if x then k else t

def lines (K J H : ℕ) : ArrayData (Rows K J Bool) :=
  ⟨code (H+1) u,code (H+1) v⟩

theorem repr (k : ℕ) (x : Rows K J Bool) :
    (lines K J H).proj k x = code (H+1) (digit k) x := by
  have he : (fun t z => k*u t z + v t z) = digit k := by
    funext t z
    cases z <;> simp [digit,u,v]
  unfold ArrayData.proj lines
  simp only [combine,he]

theorem first (hk : K < H) : Function.Injective (lines K J H).u := by
  apply code_inj (by omega : 1 < H+1)
  · intro t ht z
    unfold u
    split <;> omega
  intro t ht x y
  cases x <;> cases y <;> simp [u]

theorem first_lt (hk : K < H) (x : Rows K J Bool) :
    (lines K J H).u x < (H+1)^(K*J) := by
  apply code_lt (by omega : 1 < H+1)
  intro t ht z
  unfold u
  split <;> omega

theorem bound (hk : K < H) {k : ℕ} (hh : k ≤ H) (x : Rows K J Bool) :
    (lines K J H).proj k x < (H+1)^(K*J) := by
  rw [repr]
  apply code_lt (by omega : 1 < H+1)
  intro t ht z
  unfold digit
  split <;> omega

theorem inject {k : ℕ} (hk : K < k) (hh : k ≤ H) :
    Function.Injective ((lines K J H).proj k) := by
  rw [funext (repr k)]
  apply code_inj (by omega : 1 < H+1)
  · intro t ht z
    unfold digit
    split <;> omega
  intro t ht x y
  cases x <;> cases y <;> simp [digit] <;> omega

theorem early {k : ℕ} (hk : k < K) (A : ℕ) :
    4^J*(univ.image ((lines K J H).shift A (k+1))).card ≤
      3^J*Fintype.card (Rows K J Bool) := by
  refine (Nat.mul_le_mul_left _ (ArrayData.shift_image ..)).trans ?_
  rw [funext (repr (k+1))]
  apply compress (K:=K) (J:=J) (Z:=Bool) (H+1) (digit (k+1)) ⟨k,hk⟩
  have hd : (univ.image (digit (k+1) (k+1))).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hq
    simp [digit]
  simp only [Fintype.card_bool]
  change 4 * (univ.image (digit (k+1) (k+1))).card ≤ 3*2
  omega

end Inner
end PrimePairs
