module

public import LambertThree.Frame

@[expose] public section
noncomputable section
namespace LambertThree
open PrimePairs Finset
open scoped Classical

variable {K H B C M : ℕ}

abbrev Row (K B C : ℕ) := (First K K × Second K K B) × Box.Third K C

structure Parameters (K H B C M : ℕ) : Prop where
  less : K < H
  first : (H+1)^(K*K) ≤ B
  big : B ≤ C
  width : Middle.width K B H ≤ C
  pos : 0 < M

def firstStep (K H C M : ℕ) :=
  (Inner.lines K K H).stride (Icc 1 H) (M*(16*C+1))

def next (K H A B C : ℕ) :=
  (Middle.lines K H A B).stride (nextShifts (Inner.lines K K H) A H)
    (A*(16*C+1)*(Inner.lines K K H).modulus A)

namespace Parameters
variable (h : Parameters K H B C M)
include h

theorem firstReady : (Inner.lines K K H).Ready (Icc 1 H) (firstStep K H C M) :=
  ArrayData.ready (Inner.first h.less) (fun _ hx => (mem_Icc.mp hx).1)
    (Nat.mul_pos h.pos (Nat.succ_pos _))

theorem large : 16*C < firstStep K H C M :=
  Nat.le_of_dvd h.firstReady.positive ((dvd_mul_left ..).trans (ArrayData.multiple ..))

theorem depth : H < firstStep K H C M :=
  h.firstReady.small H (mem_Icc.mpr ⟨by have := h.less;omega,le_rfl⟩)

theorem middleReady :
    let A := firstStep K H C M
    (Middle.lines K H A B).Ready (nextShifts (Inner.lines K K H) A H) (next K H A B C) := by
  let A := firstStep K H C M
  have ht : ∀ u ∈ nextShifts (Inner.lines K K H) A H, 0 < u := by
    intro u hu
    obtain ⟨k,hk,hv⟩ := mem_biUnion.mp hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact Nat.add_pos_left (mem_Icc.mp hk).1 _
  exact ArrayData.ready (Middle.first ..) ht
    (Nat.mul_pos (Nat.mul_pos h.firstReady.positive (Nat.succ_pos _)) (ArrayData.mod_pos ..))

theorem larger : let A := firstStep K H C M
    A*(16*C) < next K H A B C := by
  let A := firstStep K H C M
  have ha : 0 < A := h.firstReady.positive
  exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) ha).trans_le
    (Nat.le_of_dvd h.middleReady.positive ((dvd_mul_right ..).trans (ArrayData.multiple ..)))

def pair : Network (First K K) (Second K K B) K H M := by
  let d := Inner.lines K K H
  let A := firstStep K H C M
  let q := Middle.lines K H A B
  let W := next K H A B C
  have hv : A*(16*C+1)*d.modulus A ∣ W := ArrayData.multiple ..
  exact ⟨d,q,A,W,(dvd_mul_right ..).trans (ArrayData.multiple ..),
    (dvd_mul_right ..).trans ((dvd_mul_right ..).trans hv),(dvd_mul_left ..).trans hv,
    h.firstReady,h.middleReady,fun _ hk hh => Inner.inject hk hh,
    fun _ hk hh i => Middle.inject hk hh h.depth ((Inner.bound h.less hh i).le.trans h.first)
      (h.width.trans (le_trans (by omega : C ≤ 16*C) h.large.le))⟩

theorem decompose {k : ℕ} (hh : k ≤ H) (i : First K K) (j : Second K K B) :
    ∃ e < C, ∃ x < C, ∃ y < C, h.pair.loc k (i,j) = k + Box.box h.pair.A h.pair.W e x y := by
  let A := firstStep K H C M
  let d := Inner.lines K K H
  let e := d.proj k i
  have he : e < B := (Inner.bound h.less hh i).trans_le h.first
  obtain ⟨hx,hy⟩ := Middle.bounds h.less hh he.le j
  refine ⟨e,he.trans_le h.big,_,hx.trans_le h.width,_,hy.trans_le h.width,?_⟩
  change k+A*e + h.pair.W * (Middle.lines K H A B).proj (k+A*e) j = _
  rw [Middle.repr,add_assoc]
  rfl

def limit := H + Box.cap h.pair.A h.pair.W C

theorem loc_max {k : ℕ} (hh : k ≤ H) (t : First K K × Second K K B) :
    h.pair.loc k t ≤ h.limit := by
  obtain ⟨e,he,x,hx,y,hy,hu⟩ := h.decompose hh t.1 t.2
  rw [hu]
  exact Nat.add_le_add hh (Box.bound _ _
    (⟨e,by omega⟩,⟨x,by omega⟩,⟨y,by omega⟩))

theorem loc_step (k : ℕ) (t : First K K × Second K K B) :
    h.pair.loc k t ≡ k [MOD h.pair.A] :=
  ((h.pair.q.mod_step _ _ _).of_dvd h.pair.dw).trans (h.pair.d.mod_step ..)

def frame : Frame (First K K) (Second K K B) (Box.Third K C) K H M := by
  let s := h.pair
  let r := Box.lines K s.A s.W C h.limit
  let R := r.stride (shifts s) (M*s.step)
  have hd : M*s.step ∣ R := ArrayData.multiple ..
  have ht : ∀ u ∈ shifts s, 0 < u := by
    intro u hu
    obtain ⟨k,hk,hv⟩ := mem_biUnion.mp hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    unfold Network.loc ArrayData.shift
    have := (mem_Icc.mp hk).1
    omega
  have hU : K ≤ h.limit := h.less.le.trans (Nat.le_add_right ..)
  exact ⟨s,r,R,(dvd_mul_right ..).trans hd,(dvd_mul_left ..).trans hd,
    ArrayData.ready (Box.first _ _ h.large h.larger) ht (Nat.mul_pos h.pos s.step_pos),
    fun k hk hh t => Box.inject hk (h.loc_max hh t) hU h.large h.larger s.dw (h.loc_step k t)
      (hh.trans_lt h.depth)⟩

end Parameters
end LambertThree
