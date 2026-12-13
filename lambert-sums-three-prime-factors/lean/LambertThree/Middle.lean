module

public import LambertThree.Budget

@[expose] public section
noncomputable section
namespace LambertThree.Middle
open PrimePairs Finset
open scoped Classical

variable {A B H K k e : ℕ}

def radix (B H : ℕ) := Outer.radix 1 B H
def width (K B H : ℕ) := (radix B H)^(K*K)
def lines (K H A B : ℕ) : ArrayData (Second K K B) :=
  ⟨code (radix B H) Outer.u,code (radix B H) (Outer.v A)⟩

def lo (k t : ℕ) (z : Fin (4*B)) := k*z.val+(4*B-z.val)*t
def hi (e : ℕ) (_ : ℕ) (z : Fin (4*B)) :=
  e*z.val+(4*B-z.val)*(4*B+z.val)+2*B*z.val

theorem digit (A k e t : ℕ) (z : Fin (4*B)) :
    Outer.digit A (k+A*e) t z = lo k t z + A*hi e t z := by
  unfold Outer.digit Outer.v lo hi
  ring

theorem rad (B H : ℕ) : 1 < radix B H := Outer.rad ..

theorem repr (A k e : ℕ) (x : Second K K B) :
    (lines K H A B).proj (k+A*e) x =
      code (radix B H) (lo k) x + A*code (radix B H) (hi e) x := by
  unfold ArrayData.proj lines
  simp only
  rw [combine _ (k+A*e) Outer.u (Outer.v A),add_comm (code _ (lo k) x) (A*_),combine _ A (hi e) (lo k)]
  exact congrArg (fun u : ℕ → Fin (4*B) → ℕ => code (radix B H) u x)
    (funext fun t => funext fun z => (digit A k e t z).trans (add_comm ..))

theorem digits (hk : K < H) (hh : k ≤ H) (he : e ≤ B)
    (t : ℕ) (ht : t < K) (z : Fin (4*B)) :
    lo k (t+1) z < radix B H ∧ hi e (t+1) z < radix B H := by
  have hw : k+1*e ≤ H+1*B := by omega
  have hu := Outer.boundDigit (A:=1) hw (show t+1 ≤ H by omega) z
  rw [digit,one_mul] at hu
  unfold radix
  omega

theorem first (K H A B : ℕ) : Function.Injective (lines K H A B).u :=
  Outer.first K K H 1 B

theorem u_bound (K H A B : ℕ) (x : Second K K B) :
    (lines K H A B).u x < width K B H := Outer.first_lt 1 H x

theorem bounds (hk : K < H) (hh : k ≤ H) (he : e ≤ B) (x : Second K K B) :
    code (radix B H) (lo k) x < width K B H ∧ code (radix B H) (hi e) x < width K B H :=
  ⟨code_lt (rad ..) (fun t ht z => (digits hk hh he t ht z).1) x,
    code_lt (rad ..) (fun t ht z => (digits hk hh he t ht z).2) x⟩

theorem decompose {x y u v A : ℕ} (hx : x < A) (hy : y < A) (he : x+A*u=y+A*v) :
    x = y ∧ u = v := by
  have hxy : x=y := by
    have hz := congrArg (· % A) he
    simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using hz
  exact ⟨hxy,Nat.eq_of_mul_eq_mul_left (by omega : 0 < A) (by omega)⟩

theorem inject (hk : K < k) (hh : k ≤ H) (ha : H < A) (he : e ≤ B)
    (hw : width K B H ≤ A) : Function.Injective ((lines K H A B).proj (k+A*e)) := by
  intro x y h
  have hK := hk.trans_le hh
  rw [repr,repr] at h
  obtain ⟨hl,hr⟩ := decompose ((bounds hK hh he x).1.trans_le hw)
    ((bounds hK hh he y).1.trans_le hw) h
  have hu := unpack (rad B H) (fun i : Pos K K => lo k (i.1.val+1) (x i))
    (fun i => lo k (i.1.val+1) (y i))
    (fun i => (digits hK hh he _ i.1.isLt _).1) (fun i => (digits hK hh he _ i.1.isLt _).1) hl
  have hv := unpack (rad B H) (fun i : Pos K K => hi e (i.1.val+1) (x i))
    (fun i => hi e (i.1.val+1) (y i))
    (fun i => (digits hK hh he _ i.1.isLt _).2) (fun i => (digits hK hh he _ i.1.isLt _).2) hr
  funext i
  apply Outer.unique A B (i.1.val+1) k e (by omega) (by omega)
  rw [digit,digit,show lo k _ (x i) = lo k _ (y i) from congrFun hu i,
    show hi e _ (x i) = hi e _ (y i) from congrFun hv i]

theorem early (hk : k < K) (he : e ≤ B) (H A W : ℕ) :
    4^K*(univ.image ((lines K H A B).shift W (k+1+A*e))).card ≤
      3^K*Fintype.card (Second K K B) := by
  refine (Nat.mul_le_mul_left _ (ArrayData.shift_image ..)).trans ?_
  have hx : (lines K H A B).proj (k+1+A*e) =
      code (K:=K) (J:=K) (radix B H) (Outer.digit (B:=B) A (k+1+A*e)) :=
    funext fun x => combine _ (k+1+A*e) Outer.u (Outer.v A) x
  rw [hx]
  exact compress _ _ ⟨k,hk⟩ (Outer.compressed A (k+1) he)

end LambertThree.Middle
