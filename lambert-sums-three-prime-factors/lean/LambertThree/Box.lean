module

public import LambertThree.Middle

@[expose] public section
noncomputable section
namespace LambertThree.Box
open PrimePairs Finset
open scoped Classical

abbrev Cube (C : ℕ) := Fin (16*C) × Fin (16*C) × Fin (16*C)
abbrev Lost (C : ℕ) := Fin (7*C) × Fin (15*C) × Fin (15*C)
variable {A W C h k t e x y : ℕ}

def box (A W a b c : ℕ) := A*a + W*(b+A*c)
def cap (A W C : ℕ) := box A W (16*C) (16*C) (16*C)
def key (A W : ℕ) (z : Cube C) := box A W z.1.val z.2.1.val z.2.2.val
def digit (A W h t : ℕ) (z : Cube C) :=
  h * key A W z + (cap A W C - key A W z)*(t+key A W z)

theorem bound (A W : ℕ) (z : Cube C) : key A W z ≤ cap A W C := by
  unfold key cap box
  exact Nat.add_le_add (Nat.mul_le_mul_left _ z.1.isLt.le)
    (Nat.mul_le_mul_left _ (Nat.add_le_add z.2.1.isLt.le (Nat.mul_le_mul_left _ z.2.2.isLt.le)))

theorem inj (ha : 16*C < A) (hw : A*(16*C) < W) : Function.Injective (key (C:=C) A W) := by
  intro i j he
  obtain ⟨h1,h23⟩ := Middle.decompose
    ((Nat.mul_le_mul_left A i.1.isLt.le).trans_lt hw)
    ((Nat.mul_le_mul_left A j.1.isLt.le).trans_lt hw) he
  obtain ⟨h2,h3⟩ := Middle.decompose (i.2.1.isLt.trans ha) (j.2.1.isLt.trans ha) h23
  exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < A) h1))
    (Prod.ext (Fin.ext h2) (Fin.ext h3))

theorem divides (hw : A ∣ W) (i j l : ℕ) : A ∣ box A W i j l :=
  dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_left hw _)

theorem identity (A W h t : ℕ) (z : Cube C) :
    digit A W h t z + key A W z * (t+key A W z) =
    cap A W C*t + key A W z*(h+cap A W C) := by
  unfold digit
  have hz := congrArg (· * (t+key A W z)) (Nat.sub_add_cancel (bound A W z))
  nlinarith only [hz]

theorem unique (ha : 16*C < A) (hw : A*(16*C) < W) (hd : A ∣ W)
    (he : h ≡ k [MOD A]) (ht : t < k) (hk : k < A) :
    Function.Injective (digit (C:=C) A W h t) := by
  intro i j h'
  have hx := identity A W h t i
  rw [h'] at hx
  have hz : ((key A W i:ℤ)-key A W j) *
      (h+(cap A W C:ℤ)-t-key A W i-key A W j) = 0 := by
    have h1 := congrArg (fun n : ℕ => (n:ℤ)) hx
    have h2 := congrArg (fun n : ℕ => (n:ℤ)) (identity A W h t j)
    push_cast at h1 h2
    nlinarith only [h1,h2]
  rcases mul_eq_zero.mp hz with hz | hz
  · exact inj ha hw (by omega)
  have eq : h+cap A W C=t+key A W i+key A W j := by omega
  have hm : h+cap A W C ≡ k [MOD A] :=
    (he.add (Nat.modEq_zero_iff_dvd.mpr (divides hd _ _ _))).trans (by rw [add_zero])
  rw [eq] at hm
  have hv : t+key A W i+key A W j ≡ t [MOD A] := by
    rw [add_assoc]
    have d : A ∣ key A W i+key A W j := dvd_add (divides hd _ _ _) (divides hd _ _ _)
    exact ((Nat.modEq_zero_iff_dvd.mpr d).add_left t).trans (by rw [add_zero])
  exact (ht.ne ((hv.symm.trans hm).eq_of_lt_of_lt (ht.trans hk) hk)).elim

theorem reflect (A W t : ℕ) (i j : Cube C) (v : ℕ)
    (he : key A W i + key A W j = cap A W C + v) :
    digit A W (t+v) t i = digit A W (t+v) t j := by
  nlinarith only [identity A W (t+v) t i,identity A W (t+v) t j,
    congrArg (· * key A W i) he,congrArg (· * key A W j) he]

end LambertThree.Box
