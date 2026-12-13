module

public import PrimePairs.StrideSize

@[expose] public section
noncomputable section
namespace PrimePairs
open Finset

variable {K H S B J : ℕ} {G : Finset ℕ}

theorem geometry (hs : 8 ≤ S) (hK : K < H) (hh : H ≤ S) (hj : K*J ≤ S)
    (hB : (H+1)^(K*J) ≤ B) (hb : B ≤ S) (hg : G ⊆ pool (2^S)) (hc : G.card ≤ 1)
    (h1 : Fintype.card (First K J) ≤ S) (h2 : Fintype.card (Second K J B) ≤ S)
    (h3 : Fintype.card (Network.Pos (First K J) (Second K J B) K H) ≤ S)
    (hM : 0 < base S G) :
    let s := assemble hK hB hM
    s.forbidden.card ≤ S^32 ∧ Room S 32 (s.step * base S G) ∧
      ∀ i, Room S 32 (s.atPos i) := by
  let d := Inner.lines K J H
  let A := d.stride (Icc 1 H) (base S G)
  let q := Outer.lines K J H A B
  let U := nextShifts d A H
  let W := q.stride U (A*d.modulus A)
  let s := assemble hK hB hM
  have h : 2 ≤ S := by omega
  have hbase := Room.base_size h hg hc
  have hT : (Icc 1 H).card ≤ S^2 := by rw [Nat.card_Icc,sq,Nat.add_sub_cancel];nlinarith
  have du (i) : Room S 3 (d.u i) :=
    (Room.small ((Inner.first_lt hK i).le.trans (hB.trans hb))).mono h (by decide)
  have dp (k) (hk : k ≤ H) (i) : Room S 3 (d.proj k i) :=
    (Room.small ((Inner.bound hK hk i).le.trans (hB.trans hb))).mono h (by decide)
  have ha : Room S 9 A := Room.stride h h1 hT hbase
    (fun _ hk => (Room.small ((mem_Icc.mp hk).2.trans hh)).mono h (by decide))
    du (fun k hk => dp k (mem_Icc.mp hk).2)
  have dm := Room.modulus h h1 ha (fun i => (du i).mono h (by decide))
  have hU (u) (hu : u ∈ U) : u ≤ H+A*B := by
    obtain ⟨k,hk,hv⟩ := mem_biUnion.mp hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact Nat.add_le_add (mem_Icc.mp hk).2 (Nat.mul_le_mul_left _
      ((Inner.bound hK (mem_Icc.mp hk).2 i).le.trans hB))
  have hu (u) (h' : u ∈ U) : Room S 18 u :=
    (((Room.small hh).add (ha.mul (Room.small hb) h) h).down (hU u h')).mono h (by decide)
  have hr := (Room.radix hs ha hb hh).power (show K*J ≤ S^1 by simpa)
  have qu (i) : Room S 18 (q.u i) := hr.down (Outer.first_lt A H i).le
  have qp (u) (hh' : u ∈ U) (i) : Room S 18 (q.proj u i) :=
    hr.down (Outer.bound hK (hU u hh') i).le
  have hw : Room S 24 W := Room.stride h h2 (Room.size_shifts d A hh h1)
    ((ha.mul dm h).mono h (by decide)) hu qu qp
  have qm := Room.modulus h h2 hw (fun i => (qu i).mono h (by decide))
  have hs' : Room S 29 s.step := dm.mul qm h
  have hl (i) : Room S 26 (s.atPos i) := by
    have hh' := shift_mem d A i.1.1 (show K+1+i.2.val ∈ Icc 1 H from
      mem_Icc.mpr ⟨by omega,by omega⟩)
    exact (hu _ hh').add (hw.mul (qp _ hh' i.1.2) h) h
  have hf := (hs'.mul (Room.gap hl h3) h).mono h (by decide : _ ≤ 32)
  exact ⟨PrimeProducts.omega_bound _ _ (Nat.mul_pos s.step_pos (gaps_pos _)) hf,
    (hs'.mul hbase h).mono h (by decide),fun i => (hl i).mono h (by decide)⟩

end PrimePairs
