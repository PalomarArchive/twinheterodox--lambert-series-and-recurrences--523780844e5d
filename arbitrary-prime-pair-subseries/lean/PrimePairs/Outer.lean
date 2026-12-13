module

public import PrimePairs.Reflection

@[expose] public section
noncomputable section
namespace PrimePairs.Outer
open Finset
variable {A B H K J : ℕ}

def radix (A B H : ℕ) :=
  2 + 4*B + ((H+A*B)*(4*B) + ((4*B)*(H+A*(8*B)) + 2*B*A*(4*B)))

def lines (K J H A B : ℕ) : ArrayData (Rows K J (Fin (4*B))) :=
  ⟨code (radix A B H) u, code (radix A B H) (v A)⟩

theorem rad (A B H : ℕ) : 1 < radix A B H := by unfold radix;omega

theorem boundDigit {h t : ℕ} (hh : h ≤ H+A*B) (ht : t ≤ H) (x : Fin (4*B)) :
    digit A h t x < radix A B H := by
  unfold digit v radix
  have h₁ := Nat.mul_le_mul hh x.isLt.le
  have h₂ := Nat.mul_le_mul (Nat.sub_le (4*B) x.val)
    (Nat.add_le_add ht (Nat.mul_le_mul_left A (show 4*B+x.val ≤ 8*B by omega)))
  have h₃ := Nat.mul_le_mul_left (2*B*A) x.isLt.le
  omega

theorem repr (h : ℕ) (x : Rows K J (Fin (4*B))) :
    (lines K J H A B).proj h x = code (radix A B H) (digit A h) x :=
  combine _ h u (v A) x

theorem first (K J H A B : ℕ) : Function.Injective (lines K J H A B).u := by
  apply code_inj (rad A B H)
  · intro t ht z
    unfold u radix
    omega
  exact fun _ _ => Fin.val_injective

theorem first_lt (A H : ℕ) (x : Rows K J (Fin (4*B))) :
    (lines K J H A B).u x < (radix A B H)^(K*J) := by
  apply code_lt (rad A B H)
  intro t ht z
  unfold u radix
  omega

theorem bound (hk : K < H) {h : ℕ} (hh : h ≤ H+A*B) (x : Rows K J (Fin (4*B))) :
    (lines K J H A B).proj h x < (radix A B H)^(K*J) := by
  rw [repr]
  exact code_lt (rad A B H) (fun _ ht => boundDigit hh (by omega)) _

theorem inject {k e : ℕ} (hk : K < k) (hh : k ≤ H) (ha : H < A) (he : e ≤ B) :
    Function.Injective ((lines K J H A B).proj (k+A*e)) := by
  rw [funext (repr _)]
  apply code_inj (rad A B H)
  · intro t ht
    exact boundDigit (Nat.add_le_add hh (Nat.mul_le_mul_left A he)) (by omega)
  intro t ht
  exact unique _ _ _ _ _ (by omega) (by omega)

theorem early {k e : ℕ} (hk : k < K) (he : e ≤ B) (H A W : ℕ) :
    4^J*(univ.image ((lines K J H A B).shift W (k+1+A*e))).card ≤
      3^J*Fintype.card (Rows K J (Fin (4*B))) := by
  refine (Nat.mul_le_mul_left _ (ArrayData.shift_image ..)).trans ?_
  rw [funext (repr _)]
  exact compress _ _ ⟨k,hk⟩ (compressed A (k+1) he)

end PrimePairs.Outer
