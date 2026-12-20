module

public import LambertVariation.Grid

@[expose] public section
noncomputable section
namespace LambertVariation.Mirror
open Finset Real Filter
open scoped Classical

variable {K H j N Q : ℕ} {y : ℝ}

namespace Grid
variable (G : Grid K H N)

def index (i : ℕ) : Fin N :=
  if h : i < N then ⟨i,h⟩ else ⟨0,by have := G.pat.many;omega⟩

theorem inject : Set.InjOn G.index (range N) := by
  intro i hi m hm he
  have := congrArg Fin.val he
  simpa only [index,dite_eq_left (mem_range.mp hi),dite_eq_left (mem_range.mp hm)] using this

def z (j : ℕ) (i : Fin N) := j*G.pat.u i+G.v i
def cap := G.pat.ceiling + ∑ i, G.z H i

theorem u_le (i : Fin N) : G.pat.u i ≤ G.cap :=
  (G.pat.u_le i).trans (Nat.le_add_right ..)

theorem z_le (i : Fin N) (hj : j ≤ H) : G.z j i ≤ G.cap := by
  have h : G.z j i ≤ G.z H i := Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) _
  exact h.trans ((single_le_sum (f:=G.z H) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    (Nat.le_add_left ..))

theorem v_le (i : Fin N) : G.v i ≤ G.cap :=
  (Nat.le_add_left ..).trans (G.z_le i (le_refl H))

end Grid

namespace Line
variable {G : Grid K H N} (D : Mesh.Progression G.pat Q y)

def c (i : Fin N) : ℕ :=
  (D.Δ.natAbs*(G.cap:ℤ)+D.Δ*(G.v i:ℤ)).toNat

theorem equation (i : Fin N) (j : ℕ) :
    (c D i:ℤ)+j*(D.p i:ℤ)=D.Δ.natAbs*(G.cap:ℤ)+j*D.α + D.Δ*(G.z j i:ℤ) := by
  have hu := G.v_le i
  have he : 0 ≤ (D.Δ.natAbs:ℤ)*G.cap+D.Δ*(G.v i:ℤ) := by
    have hh : (G.v i:ℤ) ≤ G.cap := by exact_mod_cast hu
    have ht : -(D.Δ.natAbs:ℤ) ≤ D.Δ := by omega
    nlinarith [mul_le_mul_of_nonneg_right ht (Int.natCast_nonneg (G.v i)),
      mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg D.Δ.natAbs)]
  rw [c,Int.toNat_of_nonneg he,D.affine,Grid.z];push_cast;ring

theorem equal {i m : Fin N} : c D i+j*D.p i=c D m+j*D.p m ↔ G.z j i = G.z j m := by
  zify
  rw [equation,equation,add_right_inj,mul_right_inj' D.ne]

theorem distance (hc : (G.cap:ℝ) ≤ exp y) (i m : Fin N) (hj : j ≤ H) :
    ((c D i+j*D.p i:ℕ):ℝ) ≤ ↑(c D m+j*D.p m)+exp (5*y) := by
  have hb : (↑(D.Δ.natAbs*G.cap):ℝ) ≤ exp (5*y) := by
    rw [Nat.cast_mul,show 5*y=4*y+y by ring,exp_add]
    exact mul_le_mul D.small hc (by positivity) (by positivity)
  refine le_trans ?_ (add_le_add (le_refl _) hb)
  suffices c D i+j*D.p i ≤ c D m+j*D.p m + D.Δ.natAbs*G.cap by exact_mod_cast this
  zify
  rw [equation,equation]
  have ht : D.Δ*((G.z j i:ℤ)-G.z j m) ≤ ↑D.Δ.natAbs*(G.cap:ℤ) := by
    have ha := G.z_le i hj
    have hb' := G.z_le m hj
    have hh : ((G.z j i:ℤ)-G.z j m).natAbs ≤ G.cap := by omega
    have hs := Nat.mul_le_mul_left D.Δ.natAbs hh
    rw [← Int.natAbs_mul] at hs
    rw [← Nat.cast_mul];omega
  rw [Int.natCast_natAbs] at ht;linarith

theorem base (hc : (G.cap:ℝ) ≤ exp y) (i : Fin N) : (c D i:ℝ) ≤ 2*exp (5*y) := by
  have h := G.v_le i
  have hh : c D i ≤ 2*(D.Δ.natAbs*G.cap) := by
    unfold c
    have h' := Nat.mul_le_mul_left D.Δ.natAbs h
    have h'' : (D.Δ*(G.v i:ℤ)).natAbs ≤ D.Δ.natAbs*G.cap := by
      rw [Int.natAbs_mul,Int.natAbs_natCast];exact h'
    rw [← Nat.cast_mul];omega
  refine (Nat.cast_le.mpr hh).trans ?_
  push_cast
  rw [show 5*y=4*y+y by ring,exp_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul D.small hc (by positivity) (by positivity))
    (by positivity)

theorem close (hc : (G.cap:ℝ) ≤ exp y) (i m : Fin N) :
    (D.p i:ℝ) ≤ D.p m+exp (5*y) := by
  have hh : (D.p i:ℤ)-D.p m = D.Δ*((G.pat.u i:ℤ)-G.pat.u m) := by
    rw [D.affine,D.affine];ring
  have hl : ((G.pat.u i:ℤ)-G.pat.u m).natAbs ≤ G.cap := by
    have := G.u_le i
    have := G.u_le m
    omega
  have ha := Nat.mul_le_mul_left D.Δ.natAbs hl
  rw [← Int.natAbs_mul,← hh] at ha
  have hb : D.p i ≤ D.p m+D.Δ.natAbs*G.cap := by omega
  refine (Nat.cast_le.mpr hb).trans ?_
  push_cast
  rw [show 5*y=4*y+y by ring,exp_add]
  exact add_le_add le_rfl (mul_le_mul D.small hc (by positivity) (by positivity))

end Line
end LambertVariation.Mirror
